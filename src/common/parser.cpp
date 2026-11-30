#include "logic/formula.hpp"
#include <cctype>
#include <stdexcept>

namespace logic {
    namespace {
        class Parser {
            Formulas& fs;
            std::string s;
            std::size_t pos = 0;
            void space() {
                while (pos < s.size() && std::isspace(static_cast<unsigned char> (s[pos]))) ++pos;
            }
            bool take (const std::string& t) {
                space();
                if (s.compare(pos, t.size(), t) != 0) return false;
                pos += t.size();
                return true;
            }
            [[noreturn]] void error() const {
                throw std::invalid_argument("Syntax error at byte " + std::to_string(pos + 1) + " in: " + s);
            }
            Formula unary() {
                if (take("!") || take("~") || take("¬") || take("⅂")) return fs.neg(unary());
                if (take("(")) {
                    auto f = implication();
                    if (!take(")")) error();
                    return f;
                }
                space();
                auto start = pos;
                if (pos == s.size() || !(std::isalpha(static_cast<unsigned char> (s[pos])) || s[pos] == '_')) error();
                ++pos;
                while (pos < s.size() && (std::isalnum(static_cast<unsigned char> (s[pos])) || s[pos] == '_')) ++pos;
                return fs.var(s.substr(start, pos-start));
            }
            Formula conjunction() {
                auto f = unary();
                while (take("&&") || take("&") || take("∧")) {
                    auto b = unary();
                    f = fs.neg(fs.imp(f, fs.neg(b)));
                }
                return f;
            }
            Formula disjunction() {
                auto f = conjunction();
                while (take("||") || take("|") || take("∨")) {
                    auto b = conjunction();
                    f = fs.imp(fs.neg(f), b);
                }
                return f;
            }
            Formula implication() {
                auto f = disjunction();
                if (take("->") || take("→")) return fs.imp(f, implication());
                return f;
            }
        public:
            Parser (Formulas& f, const std::string& text) : fs(f), s(text) {}
            Formula run() {
                auto f = implication();
                space();
                if (pos != s.size()) error();
                return f;
            }
        };
    }
    Formula parse (Formulas& f, const std::string& s) {
        return Parser(f, s).run();
    }
}
