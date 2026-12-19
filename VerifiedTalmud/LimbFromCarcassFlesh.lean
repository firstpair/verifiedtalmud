import VerifiedTalmud.Catalog
/-! 128b:6–7. Asked. The flag says whether from carcass. -/
namespace Talmud.LimbFromCarcassFlesh
open Catalog

def paragraph6 : List String := ["מתה", "הבהמה:", "מאי", "איכא", "בין", "אבר", "מן", "החי", "לאבר", "של", "הנבלה"]
def paragraph7 : List String := ["איכא", "בינייהו", "בשר", "הפורש", "ממנו", "מאבר", "בהמה", "דאילו", "בשר", "הפורש", "מאבר", "מן", "החי", "לא", "מטמא", "מאבר", "מן", "הנבלה", "מטמא"]

def words : List String := paragraph6 ++ paragraph7
abbrev impure5071 (carcass : Bool) : Bool := carcass

theorem textualCase  :
    ((words.drop 2).take 9 = ["מאי", "איכא", "בין", "אבר", "מן", "החי", "לאבר", "של", "הנבלה"]) ∧
    (impure5071 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 8 = ["דאילו", "בשר", "הפורש", "מאבר", "מן", "החי", "לא", "מטמא"]) ∧
    (impure5071 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimbFromCarcassFlesh
