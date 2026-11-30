#pragma once
#include "logic/formula.hpp"
#include <iosfwd>
#include <set>
#include <cstddef>

namespace logic {
    using Step = int;
    enum class Rule {
        A1,
        A2,
        A3,
        Hypothesis,
        MP,
        Deduction 
    };
    struct Line {
        Formula formula;
        Rule rule;
        Step first = -1, second = -1;
        Formula discharged = -1;
        std::set<Formula> context;
    };
    class Proof {
        Formulas& fs_;
        std::size_t limit_;
        std::vector<Line> lines_;
        std::map<Formula, Step> axioms_, hypotheses_;
        std::map<std::pair<Step, Step>, Step> mp_;
        std::map<std::pair<Step, Formula>, Step> dt_;
        Step add(Line);
    public:
        explicit Proof (Formulas& fs, std::size_t limit = 2000000) :fs_(fs), limit_(limit) {}
        Formulas& formulas () const {
            return fs_;
        }
        Line operator[] (Step i) const {
            return lines_.at(static_cast<std::size_t> (i));
        }
        std::size_t size () const {
            return lines_.size();
        }
        Step axiom (Formula);
        Step a1 (Formula a, Formula b);
        Step a2 (Formula a, Formula b, Formula c);
        Step a3 (Formula a, Formula b);
        Step hypothesis (Formula);
        Step mp (Step antecedent, Step implication);
        Step deduct (Step conclusion, Formula assumption);
        Step identity (Formula);
        Step lift (Step, Formula);
        std::vector<Step> reachable (Step) const;
    };
    int axiom_number (const Formulas&, Formula);
    bool validate_lines (const Formulas&, const std::vector<Line>&, Step root, Formula goal, bool allow_deduction, std::string& error);
    bool validate (const Proof&, Step, Formula, bool allow_deduction, std::string& error);
    void print_proof (std::ostream&, const Proof&, Step);
}
