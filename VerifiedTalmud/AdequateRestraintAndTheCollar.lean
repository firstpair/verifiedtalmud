import VerifiedTalmud.Catalog
/-! 51b:15–16. Model Hananya’s sufficiency criterion on a common scale. Exact fit is a comparison test for excess restraint. Translate the contrasting questions into bounds on the collar without settling which case the dispute concerns. -/
namespace Talmud.AdequateRestraintAndTheCollar
open Catalog

def paragraph15 : List String := ["במתניתא", "תנא", "לובדקים", "וגמל", "יוצאין", "באפסר", "כתנאי", "אין", "חיה", "יוצאה", "בסוגר", "חנניה", "אומר", "יוצאה", "בסוגר", "ובכל", "דבר", "המשתמר"]
def paragraph16 : List String := ["במאי", "עסקינן", "אילימא", "בחיה", "גדולה", "מי", "סגי", "לה", "סוגר", "ואלא", "בחיה", "קטנה", "מי", "לא", "סגי", "לה", "סוגר"]

def words : List String := paragraph15 ++ paragraph16
abbrev sufficient (strength need : Nat) : Prop := need ≤ strength
abbrev exactOnly (strength need : Nat) : Prop := strength = need

def inPassage (p : Person) : Bool :=
  if p = «hananyah» then decide ((words.drop 11).take 1 = ["חנניה"]) else
  false

theorem textualCase (s n : Nat) :
    (inPassage «hananyah» = true ∧
     (words.drop 11).take 7 = ["חנניה", "אומר", "יוצאה", "בסוגר", "ובכל", "דבר", "המשתמר"]) ∧
    (sufficient s n ∧ ¬ exactOnly s n ↔ n < s) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient exactOnly; omega

theorem consequence (c s l : Nat) :
    (inPassage «hananyah» = true ∧
     (words.drop 20).take 7 = ["אילימא", "בחיה", "גדולה", "מי", "סגי", "לה", "סוגר"] ∧
     (words.drop 27).take 8 = ["ואלא", "בחיה", "קטנה", "מי", "לא", "סגי", "לה", "סוגר"]) ∧
    (sufficient c s ∧ ¬ sufficient c l ↔ s ≤ c ∧ c < l) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient; omega

end Talmud.AdequateRestraintAndTheCollar
