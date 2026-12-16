import VerifiedTalmud.Catalog
/-! 10b:7–8. The first coordinate counts prohibitions and the second counts positive commands. The objection proposes a second prohibition while keeping one positive command. Count the two classes together. The larger total belongs to the possibility raised in the question. -/
namespace Talmud.TheAlternativeCountOfProhibitions
open Catalog

def paragraph7 : List String := ["דלמא", "אי", "מההוא", "הוה", "אמינא", "ההוא", "לעשה", "כתב", "רחמנא", "האי", "ללאו"]
def paragraph8 : List String := ["ללאו", "כתב", "קרא", "אחרינא", "(דברים", "טז,", "ד)", "ולא", "ילין", "מן", "הבשר", "אשר", "תזבח", "בערב", "ביום", "הראשון", "לבקר", "ודלמא", "לעבור", "עליו", "בשני", "לאוין", "ועשה"]

def words : List String := paragraph7 ++ paragraph8
abbrev commands107 (extra : Bool) : Nat × Nat := (if extra then 2 else 1, 1)

theorem textualCase (a : Bool) :
    ((words.drop 5).take 6 = ["ההוא", "לעשה", "כתב", "רחמנא", "האי", "ללאו"] ∧
     (words.drop 28).take 6 = ["ודלמא", "לעבור", "עליו", "בשני", "לאוין", "ועשה"]) ∧
    ((commands107 a).2 = 1 ∧ ((commands107 a).1 = 2 ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 11).take 4 = ["ללאו", "כתב", "קרא", "אחרינא"] ∧
     (words.drop 31).take 3 = ["בשני", "לאוין", "ועשה"]) ∧
    ((commands107 a).1 + (commands107 a).2 = 3 ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheAlternativeCountOfProhibitions
