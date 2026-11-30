#include "cli.hpp"
#include "logic/task1.hpp"
#include "logic/task2.hpp"
#include <fstream>
#include <iostream>
#include <limits>
#include <memory>
#include <stdexcept>

using namespace logic;

int run_cli (int argc, char** argv, bool eliminate) {
    try {
        std::string input,output;
        bool supplied = false;
        std::size_t limit = 2000000;
        for(int i = 1; i < argc; ++i) {
            std::string arg = argv[i];
            auto value = [&]() {
                if (++i >= argc) throw std::invalid_argument("Missing value after "+arg);
                return std::string(argv[i]);
            };
            if (arg == "--formula") {
                input = value();
                supplied = true;
            }
            else if (arg == "--output") output = value();
            else if (arg == "--max-nodes") {
                auto v = value();
                if (v.empty() || v.find_first_not_of("0123456789") != std::string::npos) throw std::invalid_argument("Invalid node limit");
                auto n = std::stoull(v);
                if (n == 0 || n > static_cast<unsigned long long> (std::numeric_limits<int>::max())) throw std::invalid_argument("Node limit must be 1..INT_MAX");
                limit = static_cast<std::size_t> (n);
            }
            else if (arg == "--help") {
                std::cout << "Usage: " << (eliminate ? "task2" : "task1") << " [--formula 'A -> A'] [--output proof.txt] [--max-nodes N]\n"
                    << "Without --formula, reads one formula from stdin.\n"
                    << "Operators: ! ~ ¬ ⅂; & && ∧; | || ∨; -> →.\n"
                    << "Priority: NOT > AND > OR > implication (right associative).\n"
                    << "Variables: ASCII letters/underscore, followed by letters/digits/underscore.\n"
                    << "Exit codes: 0 proved; 1 counterexample; 2 syntax/resource/I/O error.\n";
                return 0;
            }
            else throw std::invalid_argument("Unknown option: "+arg);
        }
        if (!supplied) {
            std::cerr << "Enter formula: ";
            if (!std::getline(std::cin,input)) throw std::runtime_error("No input");
        }
        Formulas fs;
        auto goal = parse(fs,input);
        std::map<std::string,bool> counter;
        std::ofstream file;
        if (!output.empty()) {
            file.open(output);
            if (!file) throw std::runtime_error("Cannot open output file");
        }
        std::ostream& out = output.empty() ? std::cout:file;
        out << "Input: " << input << "\nNormalized: " << fs.str(goal) << "\n";
        if (!tautology(fs, goal, counter)) {
            out << "NOT A TAUTOLOGY. Counterexample:\n";
            for (const auto& item: counter) out << item.first<<" = " << item.second << "\n";
            out << "Formula value = 0\n";
            out.flush();
            if (!out) throw std::runtime_error("Output write failed");
            if (!output.empty()) std::cout << "Not a tautology. Counterexample saved to " << output << "\n";
            return 1;
        }
        Proof original(fs, limit);
        task1::Prover prover(original);
        auto root = prover.prove(goal);
        std::string error;
        if (!validate(original, root, goal, true, error)) throw std::logic_error("Proof checker: "+error);
        std::unique_ptr<Proof> expanded;
        const Proof* final = &original;
        if (eliminate) {
            expanded = std::make_unique<Proof> (fs, limit);
            task2::Eliminator converter(original, *expanded);
            root = converter.eliminate(root);
            final = expanded.get();
        }
        out << "TAUTOLOGY. Proof checked. Mode: " << (eliminate ? "A1-A3 + MP only" : "A1-A3 + MP + deduction") << "\n";
        print_proof(out, *final,root);
        out.flush();
        if (!out) throw std::runtime_error("Output write failed");
        if (!output.empty()) std::cout << "Proof checked; " << final->reachable(root).size() << " lines saved to " << output << "\n";
        return 0;
    } catch(const std::exception& e) {
        std::cerr << "Error: " << e.what() << "\n";
        return 2;
    }
}
