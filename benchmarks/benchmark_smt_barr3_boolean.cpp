/***************************************************************************
 *            benchmark_smt_barr3_boolean.cpp
 *
 *  Copyright  2026  Luca Geretti
 *
 ****************************************************************************/

/*
 *  This file is part of Ariadne SMT.
 *
 *  Ariadne SMT is free software: you can redistribute it and/or modify
 *  it under the terms of the GNU General Public License as published by
 *  the Free Software Foundation, either version 3 of the License, or
 *  (at your option) any later version.
 *
 *  Ariadne SMT is distributed in the hope that it will be useful,
 *  but WITHOUT ANY WARRANTY; without even the implied warranty of
 *  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 *  GNU General Public License for more details.
 *
 *  You should have received a copy of the GNU General Public License
 *  along with Ariadne SMT.  If not, see <https://www.gnu.org/licenses/>.
 */

/** @file benchmark_smt_barr3_boolean.cpp
 *  @brief Compare CDCL and matched-domain direct disjunction search on Barr3.
 */
#include <array>
#include <iostream>
#include <limits>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

#include "smt/smt_solver.hpp"
#include "smt_barr3_full64.hpp"
#include "smt_benchmark_disjunction.hpp"
#include "threading/thread_manager.hpp"
#include "threading/threading_command_line_interface.hpp"
#include "ariadne-benchmarking.hpp"

using namespace Ariadne;
using namespace Ariadne::SmtBenchmark;
namespace Bench = Ariadne::Benchmarking;

int main(int argc, const char* argv[]) {
    try {
        Bench::Parameter<std::string> mode("mode", "direct or boolean", {"direct", "boolean"});
        Bench::Parameter<std::string> query("query", "unsafe, lie or witness", {"unsafe"});
        Bench::Parameter<unsigned> boxes("boxes", "Cumulative processed-box budget", {1u});
        Bench::Parameter<unsigned> minimization("minimize", "Theory nogood minimization budget per conflict", {0u});
        Bench::Parameter<unsigned> parallel("parallel", "1=parallel numerical search; 0=sequential", {0u});
        Bench::Parameter<unsigned> samples("samples", "Measured repetitions", {1u});
        Bench::Parameter<unsigned> cache("cache", "1=reuse compiled signed atoms in Boolean mode", {0u});
        Bench::Parameter<unsigned> witness_reuse("reuse-witness", "1=revalidate partial witnesses in Boolean mode; requires cache", {0u});
        Bench::Matrix matrix;
        matrix.add(mode).add(query).add(boxes).add(minimization).add(parallel).add(samples).add(cache).add(witness_reuse);
        Bench::CommandLine cli;
        ThreadManager::instance();
        cli.add(threading_command_line_contribution());
        cli.add_parameters(matrix);
        if (not cli.acquire(Bench::arguments(argc, argv))) {
            return 0;
        }

        // Reuse the published weights and symbolic expressions, outside timing.
        RealVariable x("barr3_boolean_x"), y("barr3_boolean_y");
        RealExpression ex = x, ey = y;
        RealSpace space({x, y});
        const auto network = TestBarr3Full64::network_and_lie(ex, ey);
        const ExactBoxType full_domain({ExactIntervalType(-3.0_x, 2.5_x),
                                       ExactIntervalType(-2.0_x, 1.0_x)});
        const ExactBoxType origin({ExactIntervalType(0.0_x, 0.0_x),
                                   ExactIntervalType(0.0_x, 0.0_x)});
        const ContinuousPredicate barrier = network.barrier >= 0;
        const RealExpression sphere_value = sqr(ex + 1) + sqr(ey + 1);
        const ContinuousPredicate sphere = sphere_value <= 0.16_pr;
        const ContinuousPredicate x_lower = ex >= 0.4_pr;
        const ContinuousPredicate x_upper_1 = ex <= 0.6_pr;
        const ContinuousPredicate x_upper_2 = ex <= 0.8_pr;
        const ContinuousPredicate y_lower = ey >= 0.1_pr;
        const ContinuousPredicate y_upper_1 = ey <= 0.5_x;
        const ContinuousPredicate y_upper_2 = ey <= 0.3_pr;
        const ContinuousPredicate lie = network.lie + network.barrier < 0;
        const ContinuousPredicate rectangle_1 = x_lower && x_upper_1 && y_lower && y_upper_1;
        const ContinuousPredicate rectangle_2 = x_lower && x_upper_2 && y_lower && y_upper_2;
        const ContinuousPredicate unsafe = barrier && (sphere || rectangle_1 || rectangle_2);
        const Disjunction unsafe_branches{
            Branch({primitive(sphere), primitive(barrier)}),
            Branch({primitive(x_lower), primitive(x_upper_1), primitive(y_lower), primitive(y_upper_1), primitive(barrier)}),
            Branch({primitive(x_lower), primitive(x_upper_2), primitive(y_lower), primitive(y_upper_2), primitive(barrier)})};
        const ContinuousPredicate lie_formula = barrier && lie;
        const Disjunction lie_branches{Branch({primitive(barrier), primitive(lie)})};
        // The published barrier is positive at the origin (existing regression).
        // Keep a disjunction, including an impossible alternative, on this domain.
        const ContinuousPredicate negative_x = ex < -1;
        const ContinuousPredicate near_origin = ex >= 0;
        const ContinuousPredicate witness_formula = barrier && (negative_x || near_origin);
        const Disjunction witness_branches{
            Branch({primitive(negative_x), primitive(barrier)}),
            Branch({primitive(near_origin), primitive(barrier)})};

        std::cout << "concurrency=" << ThreadManager::instance().concurrency() << std::endl;
        Bench::Runner runner(cli, matrix.combinations());
        Bench::Report report("Barr3 matched-domain disjunction comparison (nanoseconds)", cli.summary_fields());
        report.set_parameter_header(matrix.header());
        report.set_dimension_columns({{"Mode"}, {"Query"}, {"Boxes"}, {"Minimize"}, {"Parallel"}, {"Samples"}, {"Cache"}, {"Reuse witness"}, {"UNSAT"}, {"EPSILON_SAT"}, {"UNKNOWN"}});
        report.set_table_options(Bench::TableOptions::ruled());
        Bench::Table work({{"Mode"}, {"Query"}, {"Boxes"}, {"Minimize"}, {"Parallel"}, {"Samples"}, {"Cache"}, {"Reuse witness"},
                           {"Processed"}, {"Pruned"}, {"Split"}, {"Theory checks"}, {"Theory conflicts"},
                           {"Min checks"}, {"Theory learned"}, {"Decisions"}, {"Boolean conflicts"},
                           {"Cache hits"}, {"Cache misses"}, {"Reuse attempts"}, {"Reuse successes"}, {"Reuse (s)"}, {"Compile (s)"}, {"Reduce (s)"}, {"Epsilon (s)"}}, Bench::TableOptions::ruled());

        matrix.for_each([&](const Bench::Configuration& configuration) {
            const auto& m = configuration.value(mode);
            const auto& q = configuration.value(query);
            const unsigned budget = configuration.value(boxes);
            const unsigned min_budget = configuration.value(minimization);
            const unsigned par = configuration.value(parallel);
            const unsigned n = configuration.value(samples);
            const unsigned reuse = configuration.value(cache);
            const unsigned reuse_witness = configuration.value(witness_reuse);
            if ((m != "direct" && m != "boolean") ||
                (q != "unsafe" && q != "lie" && q != "witness") ||
                budget == 0u || par > 1u || n == 0u || reuse > 1u || reuse_witness > 1u ||
                (reuse_witness != 0u && (reuse == 0u || m != "boolean"))) {
                throw std::invalid_argument("Invalid Barr3 Boolean benchmark configuration");
            }
            const auto& domain = q == "witness" ? origin : full_domain;
            const auto& formula = q == "unsafe" ? unsafe : (q == "lie" ? lie_formula : witness_formula);
            const auto& branches = q == "unsafe" ? unsafe_branches : (q == "lie" ? lie_branches : witness_branches);
            const SmtSolver solver(SmtSolverConfiguration(0.00001_pr, min_budget,
                std::numeric_limits<SizeType>::max(), budget,
                false, false, false, true, true, true,
                false, false, false, false, false, reuse != 0u, reuse_witness != 0u));
            std::optional<SmtResult> result;
            std::array<Bench::Samples, 17u> measures;
            unsigned round = 0u, unsat_count = 0u, sat_count = 0u, unknown_count = 0u;
            runner.configuration_started(configuration);
            const auto durations = runner.run(configuration.label(), n,
                [&] { result.reset(); },
                [&] {
                    if (m == "direct") {
                        result.emplace(solve_disjunction(space, domain, branches, budget, min_budget, par != 0u));
                    } else {
                        result.emplace(par != 0u ? solver.solve_parallel(space, domain, formula)
                                                : solver.solve(space, domain, formula));
                    }
                },
                [&] {
                    if (not result) {
                        throw std::logic_error("Missing SMT result");
                    }
                    if (result->is_epsilon_sat() &&
                        not witness_satisfies_disjunction(solver, space, branches, result->witness())) {
                        throw std::logic_error("Barr3 witness failed direct epsilon verification");
                    }
                    if (q == "witness" && result->is_unsat()) {
                        throw std::logic_error("Known Barr3 witness incorrectly rejected");
                    }
                    if (round++ < runner.warmups()) {
                        return;
                    }
                    unsat_count += result->is_unsat() ? 1u : 0u;
                    sat_count += result->is_epsilon_sat() ? 1u : 0u;
                    unknown_count += result->is_unknown() ? 1u : 0u;
                    const auto& st = result->statistics();
                    const std::array<double, 17u> values{
                        static_cast<double>(st.boxes_processed), static_cast<double>(st.boxes_pruned),
                        static_cast<double>(st.boxes_split), static_cast<double>(st.theory_checks),
                        static_cast<double>(st.theory_conflicts), static_cast<double>(st.theory_minimization_checks),
                        static_cast<double>(st.theory_learned_clauses), static_cast<double>(st.boolean_decisions),
                        static_cast<double>(st.boolean_conflicts),
                        static_cast<double>(st.theory_compilation_cache_hits),
                        static_cast<double>(st.theory_compilation_cache_misses),
                        static_cast<double>(st.theory_witness_reuse_attempts),
                        static_cast<double>(st.theory_witness_reuse_successes), st.theory_witness_reuse_seconds,
                        st.theory_compile_seconds,
                        st.reduction_seconds, st.epsilon_check_seconds};
                    for (SizeType i = 0u; i < values.size(); ++i) {
                        measures[i].add(values[i]);
                    }
                    if (result->is_unknown()) {
                        std::cout << "[" << configuration.label() << "] UNKNOWN: "
                                  << result->unknown_reason() << std::endl;
                    }
                });
            std::vector<std::string> dimensions{m, q, std::to_string(budget), std::to_string(min_budget),
                                               std::to_string(par), std::to_string(n), std::to_string(reuse), std::to_string(reuse_witness)};
            auto timing_row = dimensions;
            timing_row.push_back(std::to_string(unsat_count));
            timing_row.push_back(std::to_string(sat_count));
            timing_row.push_back(std::to_string(unknown_count));
            report.add_row(timing_row, Bench::summarize(durations));
            for (const auto& measure: measures) {
                dimensions.push_back(Bench::Table::number(Bench::summarize(measure).median));
            }
            work.add_row(dimensions);
            runner.configuration_completed(configuration);
        });
        report.print();
        LOGGING_PRINTLN("Barr3 numerical and Boolean work (medians; UNKNOWN is a bounded-work observation)")
        LOGGING_PRINTLN(work.str())
        return 0;
    } catch (const std::exception& error) {
        LOGGING_PRINTLN("benchmark_smt_barr3_boolean: " << error.what())
        return 1;
    }
}
