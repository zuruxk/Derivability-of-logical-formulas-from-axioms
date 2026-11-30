#include "logic/task1.hpp"
#include "logic/task2.hpp"
#include <iostream>
#include <stdexcept>
#include <random>

using namespace logic;

void require(bool ok, const std::string& msg) {
    if (!ok) throw std::runtime_error(msg);
}
void prove_both (Formulas& fs, Formula goal, const std::string& label) {
    Proof p(fs);
    task1::Prover prover(p);
    auto r = prover.prove(goal);
    std::string error;
    require(validate(p, r,goal, true, error), "Task 1: " + error);
    Proof q(fs);
    task2::Eliminator e(p, q);
    auto s = e.eliminate(r);
    require(validate(q, s, goal, false, error), "Task 2: " + error);
    for (auto i: q.reachable(s)) require(q[i].rule <= Rule::A3 || q[i].rule == Rule::MP, "Unexpected rule");
    std::cout << label << ": OK; task1=" << p.reachable(r).size() << ", task2=" << q.reachable(s).size() << " lines\n";
}
void axioms() {
    const char* formulas[] = {
        "A -> (B -> A)",
        "(A -> (B -> C)) -> ((A -> B) -> (A -> C))",
        "(!B -> !A) -> ((!B -> A) -> B)",
        "A & B -> A", "A & B -> B", "A -> (B -> (A & B))",
        "A -> (A | B)", "B -> (A | B)",
        "(A -> C) -> ((B -> C) -> ((A | B) -> C))",
        "!A -> (A -> B)", "A | !A"};
    for (int i = 0; i < 11; ++i) {
        Formulas fs;
        prove_both(fs, parse(fs, formulas[i]), "A" + std::to_string(i + 1));
    }
}
void parser() {
    Formulas fs;
    require(parse(fs, "A -> B -> C") == parse(fs, "A -> (B -> C)"), "Right association");
    require(parse(fs, "!A & B | C -> D") == parse(fs, "((!A & B) | C) -> D"), "Priority");
    require(parse(fs, "A ∧ B") == parse(fs, "!(A -> !B)"), "AND rewrite");
    require(parse(fs, "A ∨ B") == parse(fs, "!A -> B"), "OR rewrite");
    require(parse(fs, "¬A → (⅂B || C)") == parse(fs, "!A -> (!B | C)"), "Unicode");
    require(parse(fs, "p_12 && q") == parse(fs, "~(p_12 -> ~q)"), "Identifiers");
    for (const auto& s: {"", "A ->", "A B", "(A", "A)", "A + B", "&A", "1", "A <-> B"}) {
        bool failed = false;
        try {
            parse(fs, s);
        } catch(const std::invalid_argument&) {
            failed = true;
        }
        require(failed, "Accepted invalid input: " + std::string(s));
    }
    for (const auto& s: {"A", "A -> B", "A & !A", "!(A -> A)"}) {
        auto f = parse(fs, s);
        std::map<std::string, bool> v;
        require(!tautology(fs, f, v) && !fs.eval(f, v), "Bad counterexample");
        Proof p(fs);
        task1::Prover prover(p);
        bool rejected = false;
        try {
            prover.prove(f);
        } catch(const std::invalid_argument&) {
            rejected = true;
        }
        require(rejected, "Proved non-tautology");
    }
    std::cout << "Parser, normalization, counterexamples: OK\n";
}
void checker() {
    Formulas fs;
    auto a = fs.var("A"), b = fs.var("B");
    std::string err;
    std::vector<Line> ls {{a, Rule::A1, -1, -1, -1, {}}};
    require(!validate_lines(fs, ls, 0, a, true, err), "Fake axiom accepted");
    ls = {{a, Rule::Hypothesis, -1, -1, -1, {a}}};
    require(!validate_lines(fs, ls, 0, a, true, err), "Open root accepted");
    ls = {{a, Rule::Hypothesis, -1, -1, -1, {}}};
    require(!validate_lines(fs, ls, 0, a, true, err), "Forged context accepted");
    ls = {{fs.imp(a, fs.imp(b, a)), Rule::A1, -1, -1, -1, {}}, {a, Rule::MP, 0, 0, -1, {}}};
    require(!validate_lines(fs, ls, 1, a, true, err), "Bad MP accepted");
    ls = {{a, Rule::MP, 1, 1, -1, {}}};
    require(!validate_lines(fs, ls, 0, a, true, err), "Forward reference accepted");
    ls = {{a, Rule::Hypothesis, -1, -1, -1, {a}}, {fs.imp(a, a), Rule::Deduction, 0, -1, a, {}}};
    require(validate_lines(fs, ls, 1, fs.imp(a, a), true, err), "Valid DT rejected");
    require(!validate_lines(fs, ls, 1, fs.imp(a, a), false, err), "DT accepted in task2");
    ls[1].discharged = b;
    require(!validate_lines(fs, ls, 1, fs.imp(a, a), true, err), "Wrong discharge accepted");
    Proof p(fs, 1);
    p.hypothesis(a);
    bool limited = false;
    try {
        p.hypothesis(b);
    } catch(const std::runtime_error&) {
        limited = true;
    }
    require(limited, "Limit ignored");
    std::cout << "Checker corruption and resource limit tests: OK\n";
}
Formula random_formula (Formulas& fs, std::mt19937& rng, int depth) {
    if (depth == 0) return fs.var(rng() % 2 ? "A" : "B");
    if (rng() % 3 == 0) return fs.neg(random_formula(fs, rng, depth - 1));
    auto a = random_formula(fs, rng, depth - 1), b = random_formula(fs, rng, depth - 1);
    return fs.imp(a, b);
}
void generated() {
    for (const auto& s: {"A -> A", "!!A -> A", "A -> !!A", "((A -> B) -> A) -> A",
        "(A -> B) -> (!B -> !A)", "!(A & B) -> (!A | !B)",
        "(A & (A -> B)) -> B", "(A | B) -> (B | A)"}) {
        Formulas fs;
        prove_both(fs, parse(fs, s), s);
    }
    std::mt19937 rng(2026);
    int yes = 0, no = 0;
    for (int i = 0; i < 40; ++i) {
        Formulas fs;
        auto f = random_formula(fs, rng, 3);
        std::map<std::string, bool> v;
        if (tautology(fs, f, v)) {
            ++yes;
            prove_both(fs, f, "random " + std::to_string(i));
        }
        else {
            ++no;
            require(!fs.eval(f, v), "Wrong false valuation");
        }
    }
    Formulas fs;
    auto a = fs.var("A"), b = fs.var("B");
    for (int x = 0; x < 2; ++x) for (int y = 0; y < 2; ++y) {
        std::map<std::string, bool> v{{"A", x != 0}, {"B", y != 0}};
        require(fs.eval(fs.imp(a, b), v) == (!x || y), "Implication semantics");
        require(fs.eval(parse(fs, "A & B"), v) == (x && y), "AND semantics");
        require(fs.eval(parse(fs, "A | B"), v) == (x || y), "OR semantics");
    }
    std::cout << "Random sample: " << yes << " tautologies, " << no << " non-tautologies\n";
}
int main (int argc, char** argv) {
    try {
        std::string mode = argc > 1 ? argv[1] : "all";
        if (mode == "all" || mode == "axioms") axioms();
        if (mode == "all" || mode == "parser") parser();
        if (mode == "all" || mode == "checker") checker();
        if (mode == "all" || mode == "generated") generated();
        if (mode != "all" && mode != "axioms" && mode != "parser" && mode != "checker" && mode != "generated") throw std::invalid_argument("Unknown test group");
        return 0;
    } catch(const std::exception& e) {
        std::cerr << "TEST FAILED: " << e.what() << "\n";
        return 1;
    }
}
