import VerifiedTalmud.Catalog
/-! 73b:6–8. Within this baraita model the scope for gentile donors. The burnt offering is explicit. Combine the two comprehensive phrases into one step. Incense denotes frankincense. -/
namespace Talmud.GradualExtensionOfVoluntaryOfferings
open Catalog

def paragraph6 : List String := ["דתניא", "(ויקרא", "כב,", "ג)", "איש", "מה", "תלמוד", "לאמר", "איש", "איש", "לרבות", "את", "העובדי", "כוכבים", "שנודרין", "נדרים", "ונדבות", "כישראל"]
def paragraph7 : List String := ["(ויקרא", "כב,", "יח)", "אשר", "יקריבו", "לה'", "לעולה", "אין", "לי", "אלא", "עולה", "שלמים", "מנין", "תלמוד", "לומר", "נדריהם", "תודה", "מנין", "תלמוד", "לומר", "נדבותם"]
def paragraph8 : List String := ["מנין", "לרבות", "העופות", "והיין", "והלבונה", "והעצים", "תלמוד", "לאמר", "נדריהם", "לכל", "נדריהם", "נדבותם", "לכל", "נדבותם"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
inductive Gift where | burnt | peace | thanks | birds | wine | incense | wood deriving DecidableEq
abbrev admitted (vows gifts broad : Bool) : Gift → Bool
  | .burnt => true
  | .peace => vows
  | .thanks => gifts
  | _ => broad

theorem textualCase (v g : Bool) :
    ((words.drop 8).take 6 = ["איש", "איש", "לרבות", "את", "העובדי", "כוכבים"] ∧
     (words.drop 29).take 10 = ["שלמים", "מנין", "תלמוד", "לומר", "נדריהם", "תודה", "מנין", "תלמוד", "לומר", "נדבותם"]) ∧
    ((admitted v g false .burnt && admitted v g false .peace && admitted v g false .thanks) = true ↔ v = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases g <;> decide

theorem consequence (k : Gift) :
    ((words.drop 39).take 6 = ["מנין", "לרבות", "העופות", "והיין", "והלבונה", "והעצים"] ∧
     (words.drop 48).take 5 = ["לכל", "נדריהם", "נדבותם", "לכל", "נדבותם"]) ∧
    ((admitted true true true k ≠ admitted true true false k) ↔ (k = .birds ∨ k = .wine ∨ k = .incense ∨ k = .wood)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.GradualExtensionOfVoluntaryOfferings
