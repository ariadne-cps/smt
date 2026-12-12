/***************************************************************************
 *            smt_benchmark_disjunction.hpp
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

/** @file smt_benchmark_disjunction.hpp
 *  @brief Matched-domain direct disjunction reference for SMT benchmarks.
 */
#ifndef ARIADNE_SMT_BENCHMARK_DISJUNCTION_HPP
#define ARIADNE_SMT_BENCHMARK_DISJUNCTION_HPP

#include <algorithm>
#include <limits>
#include <stdexcept>
#include <vector>

#include "smt/smt_solver.hpp"

namespace Ariadne::SmtBenchmark {

using Branch = List<SmtTheoryPrimitiveLiteral>;
using Disjunction = std::vector<Branch>;

inline SmtTheoryPrimitiveLiteral primitive(const ContinuousPredicate& predicate) {
    auto alternatives = normalize_smt_theory_literal(make_smt_theory_literal(predicate));
    if (alternatives.size() != 1u || alternatives[0u].size() != 1u) {
        throw std::invalid_argument("Expected a primitive predicate");
    }
    return alternatives[0u][0u];
}

// A single cumulative box budget is shared across branches, just as
// SmtCdclSearch shares its budget across numerical theory calls.
inline SmtResult solve_disjunction(const RealSpace& space, const ExactBoxType& domain,
                                   const Disjunction& branches, SizeType boxes,
                                   SizeType minimization, bool parallel) {
    SmtSearchStatistics stats;
    auto reason = SmtUnknownReason::NONE;
    for (const auto& branch: branches) {
        const SizeType remaining = boxes - std::min(boxes, stats.boxes_processed);
        if (remaining == 0u) {
            reason = SmtSolverTestSupport::combine_unknown_reasons(reason, SmtUnknownReason::RESOURCE_EXHAUSTED);
            break;
        }
        const SmtSolver solver(SmtSolverConfiguration(0.00001_pr, minimization,
            std::numeric_limits<SizeType>::max(), remaining,
            false, false, false, true, true, true));
        const auto result = parallel ? solver.solve_parallel(space, domain, branch)
                                     : solver.solve(space, domain, branch);
        SmtSolverTestSupport::accumulate_statistics(stats, result.statistics());
        if (result.is_epsilon_sat()) {
            return SmtResult::epsilon_sat(result.witness(), stats);
        }
        if (result.is_unknown()) {
            reason = SmtSolverTestSupport::combine_unknown_reasons(reason, result.unknown_reason());
        }
    }
    return reason == SmtUnknownReason::NONE ? SmtResult::unsat(stats)
                                            : SmtResult::unknown(reason, stats);
}

inline bool witness_satisfies_disjunction(const SmtSolver& solver, const RealSpace& space,
                                          const Disjunction& branches, const UpperBoxType& witness) {
    for (const auto& branch: branches) {
        if (SmtSolverTestSupport::epsilon_satisfied(solver, space, witness, branch)) {
            return true;
        }
    }
    return false;
}

} // namespace Ariadne::SmtBenchmark
#endif
