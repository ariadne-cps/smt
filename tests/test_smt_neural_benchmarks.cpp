/***************************************************************************
 *            test_smt_neural_benchmarks.cpp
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

/** @file tests/test_smt_neural_benchmarks.cpp
 *  @brief Test Barr3 neural verification and scaling fixtures.
 */

/***************************************************************************
 *            test_smt_neural_benchmarks.cpp
 *
 *  Fast regression smoke test for the published Barr3 neural barrier.
 *  Performance and scaling measurements live in benchmark_smt_barr3_verification.
 ***************************************************************************/

#include <iostream>
#include <limits>

#include "logging/test_runner.hpp"
#include "smt/smt_solver.hpp"
#include "smt_barr3_full64.hpp"
#include "../benchmarks/smt_benchmark_disjunction.hpp"

#include "ariadne-testing.hpp"

using namespace Ariadne;

class TestSmtNeuralBenchmarks : public Ariadne::Testing::ContextFixture {
  public:
    using ContextFixture::ContextFixture;

  public:
    Void test_matched_disjunction() {
        using namespace Ariadne::SmtBenchmark;
        RealVariable x("neural_disjunction_x");
        RealExpression ex = x;
        RealSpace space({x});
        const ExactBoxType domain({ExactIntervalType(0.0_x, 0.0_x)});
        const ContinuousPredicate output = tanh(ex) >= -0.5_x;
        const ContinuousPredicate left = ex < -1;
        const ContinuousPredicate right = ex > 1;
        const ContinuousPredicate inside = ex >= 0;
        const SmtSolver solver(SmtSolverConfiguration(0.00001_pr, 0u,
            std::numeric_limits<SizeType>::max(), 16u,
            false, false, false, true, true, true));
        const Disjunction sat{Branch({primitive(left), primitive(output)}),
                              Branch({primitive(inside), primitive(output)})};
        const auto direct_sat = solve_disjunction(space, domain, sat, 16u, 0u, false);
        const auto boolean_sat = solver.solve(space, domain, output && (left || inside));
        ARIADNE_TESTING_PROVE(direct_sat.is_epsilon_sat());
        ARIADNE_TESTING_PROVE(boolean_sat.is_epsilon_sat());
        ARIADNE_TESTING_PROVE(witness_satisfies_disjunction(solver, space, sat, direct_sat.witness()));
        ARIADNE_TESTING_PROVE(witness_satisfies_disjunction(solver, space, sat, boolean_sat.witness()));
        const Disjunction unsat{Branch({primitive(left), primitive(output)}),
                                Branch({primitive(right), primitive(output)})};
        ARIADNE_TESTING_PROVE(solve_disjunction(space, domain, unsat, 16u, 0u, false).is_unsat());
        ARIADNE_TESTING_PROVE(solver.solve(space, domain, output && (left || right)).is_unsat());
        const auto limited = solve_disjunction(space, domain, sat, 0u, 0u, false);
        ARIADNE_TESTING_PROVE(limited.is_unknown());
        ARIADNE_TESTING_EXPECT_EQUAL(limited.unknown_reason(), SmtUnknownReason::RESOURCE_EXHAUSTED);
    }

    Void test_signed_atom_cache() {
        using namespace Ariadne::SmtBenchmark;
        RealVariable x("cache_x");
        RealExpression ex = x;
        RealSpace space({x});
        const ExactBoxType domain({ExactIntervalType(0, 0)});
        const ContinuousPredicate output = tanh(ex) >= -0.5_x;
        const ContinuousPredicate left = ex < -1;
        const ContinuousPredicate inside = ex >= 0;
        const Disjunction branches{Branch({primitive(output), primitive(left)}),
                                   Branch({primitive(output), primitive(inside)})};
        const auto config = [](SizeType budget, bool cache) {
            return SmtSolverConfiguration(0.00001_pr, 0u,
                std::numeric_limits<SizeType>::max(), budget,
                false, false, false, true, true, true,
                false, false, false, false, false, cache);
        };
        const SmtSolver uncached(config(16u, false));
        const SmtSolver cached(config(16u, true));
        const auto formula = output && (left || inside);
        const auto reference = uncached.solve(space, domain, formula);
        const auto result = cached.solve(space, domain, formula);
        ARIADNE_TESTING_PROVE(reference.is_epsilon_sat());
        ARIADNE_TESTING_PROVE(result.is_epsilon_sat());
        ARIADNE_TESTING_PROVE(witness_satisfies_disjunction(cached, space, branches, result.witness()));
        ARIADNE_TESTING_EXPECT_EQUAL(reference.statistics().theory_compilation_cache_hits, 0u);
        ARIADNE_TESTING_PROVE(result.statistics().theory_compilation_cache_hits > 0u);
        ARIADNE_TESTING_PROVE(result.statistics().theory_compilation_cache_misses > 0u);
        ARIADNE_TESTING_EXPECT_EQUAL(result.statistics().boxes_processed, reference.statistics().boxes_processed);
        ARIADNE_TESTING_EXPECT_EQUAL(result.statistics().theory_checks, reference.statistics().theory_checks);
        const auto again = cached.solve(space, domain, formula);
        ARIADNE_TESTING_EXPECT_EQUAL(again.statistics().theory_compilation_cache_misses,
                                     result.statistics().theory_compilation_cache_misses);
        const ContinuousPredicate eq = (ex == 1);
        ARIADNE_TESTING_PROVE(cached.solve(space, domain, output && eq).is_unsat());
        ARIADNE_TESTING_PROVE(uncached.solve(space, domain, output && eq).is_unsat());
        ARIADNE_TESTING_PROVE(cached.solve(space, domain, output && !eq).is_epsilon_sat());
        ARIADNE_TESTING_PROVE(uncached.solve(space, domain, output && !eq).is_epsilon_sat());
        const SmtSolver limited(config(0u, true));
        const auto exhausted = limited.solve(space, domain, formula);
        ARIADNE_TESTING_PROVE(exhausted.is_unknown());
        ARIADNE_TESTING_EXPECT_EQUAL(exhausted.unknown_reason(), SmtUnknownReason::RESOURCE_EXHAUSTED);
        ARIADNE_TESTING_EXPECT_EQUAL(exhausted.statistics().boxes_processed, 0u);
    }

    Void test_partial_witness_reuse() {
        using namespace Ariadne::SmtBenchmark;
        RealVariable x("witness_reuse_x");
        RealExpression ex = x;
        RealSpace space({x});
        const ExactBoxType origin({ExactIntervalType(0, 0)});
        const ContinuousPredicate output = tanh(ex) >= -0.5_x;
        const ContinuousPredicate left = ex < -1;
        const ContinuousPredicate right = ex > 1;
        const ContinuousPredicate inside = ex >= 0;
        const auto config = [](SizeType budget, bool reuse) {
            return SmtSolverConfiguration(0.00001_pr, 0u,
                std::numeric_limits<SizeType>::max(), budget,
                false, false, false, true, true, true,
                false, false, false, false, false, true, reuse);
        };
        const SmtSolver baseline(config(16u, false));
        const SmtSolver solver(config(16u, true));
        const auto formula = output && (left || inside);
        const auto reference = baseline.solve(space, origin, formula);
        const auto result = solver.solve(space, origin, formula);
        const Disjunction branches{Branch({primitive(output), primitive(left)}),
                                   Branch({primitive(output), primitive(inside)})};
        ARIADNE_TESTING_PROVE(reference.is_epsilon_sat());
        ARIADNE_TESTING_PROVE(result.is_epsilon_sat());
        ARIADNE_TESTING_PROVE(witness_satisfies_disjunction(solver, space, branches, result.witness()));
        ARIADNE_TESTING_PROVE(result.statistics().theory_witness_reuse_successes > 0u);
        ARIADNE_TESTING_PROVE(result.statistics().boxes_processed < reference.statistics().boxes_processed);
        const auto again = solver.solve(space, origin, formula);
        ARIADNE_TESTING_EXPECT_EQUAL(again.statistics().theory_witness_reuse_successes,
                                     result.statistics().theory_witness_reuse_successes);
        // A witness for the forced output alone cannot certify an impossible branch.
        const auto impossible = solver.solve(space, origin, output && (left || right));
        ARIADNE_TESTING_PROVE(impossible.is_unsat());
        ARIADNE_TESTING_EXPECT_EQUAL(impossible.statistics().theory_witness_reuse_successes, 0u);
        // Zero budget cannot manufacture a partial witness.
        const SmtSolver limited(config(0u, true));
        const auto exhausted = limited.solve(space, origin, formula);
        ARIADNE_TESTING_PROVE(exhausted.is_unknown());
        ARIADNE_TESTING_EXPECT_EQUAL(exhausted.statistics().theory_witness_reuse_successes, 0u);

        // A partial witness over a broad domain need not satisfy a later atom.
        // The ordinary numerical search must still be able to certify a subbox.
        const ExactBoxType domain({ExactIntervalType(0, 1)});
        const ContinuousPredicate low = ex <= 0.25_x;
        const ContinuousPredicate high = ex >= 0.75_x;
        const Disjunction separated{Branch({primitive(output), primitive(low)}),
                                     Branch({primitive(output), primitive(high)})};
        const auto fallback = solver.solve(space, domain, output && (low || high));
        ARIADNE_TESTING_PROVE(fallback.is_epsilon_sat());
        ARIADNE_TESTING_PROVE(witness_satisfies_disjunction(solver, space, separated, fallback.witness()));
    }

    Void test_barr3_full64_smoke() {
        ARIADNE_TESTING_NOTE("=== SMT neural regression: published Barr3 2-64-64-1 ===");

        RealVariable bx("barr3_64_x"), by("barr3_64_y");
        RealExpression ebx = bx, eby = by;
        RealSpace space({bx, by});
        RealExpression barrier = TestBarr3Full64::network(ebx, eby);

        auto barrier_function = make_function(space, barrier);
        UpperBoxType origin = ExactBoxType({ExactIntervalType(0.0_x, 0.0_x),
                                            ExactIntervalType(0.0_x, 0.0_x)});
        UpperIntervalType origin_image = apply(barrier_function, origin);
        ARIADNE_TESTING_PROVE(definitely(subset(
            origin_image,
            ExactIntervalType(3.809_pr, 3.810_pr))));

        auto alternatives = normalize_smt_theory_literal(
            make_smt_theory_literal(barrier == 0));
        ARIADNE_TESTING_EXPECT_EQUAL(alternatives.size(), 1u);
        ARIADNE_TESTING_EXPECT_EQUAL(alternatives[0].size(), 1u);

        List<SmtTheoryPrimitiveLiteral> literals({alternatives[0][0]});
        ExactBoxType barr3_domain({ExactIntervalType(-3.0_x, 2.5_x),
                                   ExactIntervalType(-2.0_x, 1.0_x)});
        SmtSolver solver(SmtSolverConfiguration(
            0.01_pr,
            std::numeric_limits<SizeType>::max(),
            std::numeric_limits<SizeType>::max(),
            1u,
            false,
            false,
            false,
            false,
            false,
            false));

        SmtResult solve_result = solver.solve(space, barr3_domain, literals);

        ARIADNE_TESTING_PROVE(solve_result.is_unknown());
        ARIADNE_TESTING_EXPECT_EQUAL(
            solve_result.unknown_reason(), SmtUnknownReason::RESOURCE_EXHAUSTED);
        ARIADNE_TESTING_EXPECT_EQUAL(solve_result.statistics().boxes_processed, 1u);
        ARIADNE_TESTING_EXPECT_EQUAL(solve_result.statistics().boxes_split, 1u);
        ARIADNE_TESTING_EXPECT_EQUAL(solve_result.statistics().box_budget_exhaustions, 1u);
        ARIADNE_TESTING_EXPECT_EQUAL(
            solve_result.statistics().fused_direct_classification_boxes, 1u);
        ARIADNE_TESTING_EXPECT_EQUAL(
            solve_result.statistics().sensitivity_guided_splits, 0u);
    }
};

int main(int argc, char** argv) {
    ARIADNE_TESTING_SUITE("test_smt_neural_benchmarks");
    ARIADNE_TESTING_ADD_TEST(TestSmtNeuralBenchmarks, test_barr3_full64_smoke);
    ARIADNE_TESTING_ADD_TEST(TestSmtNeuralBenchmarks, test_matched_disjunction);
    ARIADNE_TESTING_ADD_TEST(TestSmtNeuralBenchmarks, test_signed_atom_cache);
    ARIADNE_TESTING_ADD_TEST(TestSmtNeuralBenchmarks, test_partial_witness_reuse);
    return Ariadne::Testing::run_logging_suite(ariadne_test_suite, argc, argv);
}
