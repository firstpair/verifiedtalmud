import VerifiedTalmud.Catalog
/-! 64b:10–11. Compare pooling kidneys, burning them individually later, and immediately exchanging each for a counting token. Assume exchange returns each kidney in time to accompany the rest of its own offering. -/
namespace Talmud.TemporaryCountingAndTwoOfferingConstraints
open Catalog

def paragraph10 : List String := ["נטל", "כוליא", "הא", "בעי", "אקטורה", "דהדר", "מקטיר", "להו", "והכתיב", "(ויקרא", "ג,", "ה)", "והקטירו", "שלא", "יערב", "חלביו", "של", "זה", "בזה"]
def paragraph11 : List String := ["דהדר", "מקטיר", "להו", "חדא", "חדא", "והתניא", "(ויקרא", "ג,", "טז)", "והקטירם", "שיהא", "כולו", "כאחד", "אלא", "תפיסה", "בעלמא", "דשקיל", "מינייהו", "עד", "דיהבין", "ליה", "מידי", "אחרינא:"]

def words : List String := paragraph10 ++ paragraph11
inductive Plan where | pool | oneByOne | token deriving DecidableEq
abbrev separate (p : Plan) := p != .pool
abbrev together (p : Plan) := p == .token

theorem textualCase (p : Plan) :
    ((words.drop 13).take 6 = ["שלא", "יערב", "חלביו", "של", "זה", "בזה"] ∧
     (words.drop 19).take 5 = ["דהדר", "מקטיר", "להו", "חדא", "חדא"]) ∧
    ((separate p = true ∧ together p = false) ↔ p = .oneByOne) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Plan) :
    ((words.drop 29).take 3 = ["שיהא", "כולו", "כאחד"] ∧
     (words.drop 33).take 9 = ["תפיסה", "בעלמא", "דשקיל", "מינייהו", "עד", "דיהבין", "ליה", "מידי", "אחרינא:"]) ∧
    ((separate p = true ∧ together p = true) ↔ p = .token) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TemporaryCountingAndTwoOfferingConstraints
