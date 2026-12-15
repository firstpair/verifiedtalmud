import VerifiedTalmud.Catalog
/-! 63b:1. The flag says the leaven is with someone in the court; Rabbi Yoḥanan holds him liable even when it is not. The flag says the leaven is with someone in the court; Reish Lakish requires “over” to mean nearby, so without it the requirement fails. -/
namespace Talmud.LeavenNearTheSlaughterer
open Catalog

def words : List String := ["או", "לאחד", "מבני", "חבורה", "ועד", "שיהא", "עמו", "בעזרה", "ר'", "יוחנן", "אמר", "אע\"פ", "שאין", "עמו", "בעזרה", "במאי", "קמיפלגי", "אילימא", "בעל", "בסמוך", "קמיפלגי", "דרבי", "שמעון", "בן", "לקיש", "סבר", "על", "בסמוך", "ורבי", "יוחנן", "סבר", "לא", "בעינן", "על", "בסמוך", "והא", "איפלגו", "בה", "חדא", "זימנא"]

abbrev liable (p : Person) (leavenNearby : Bool) : Bool := if p = «rabbi-yochanan-b-napacha» then true else leavenNearby
abbrev needsNearby (p : Person) (withOwnerInCourt : Bool) : Bool := decide (p = «rabbi-shimon-b-lakish») && !withOwnerInCourt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 21).take 4 = ["דרבי", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 3 = ["שאין", "עמו", "בעזרה"]) ∧
    (liable «rabbi-yochanan-b-napacha» b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 25).take 3 = ["סבר", "על", "בסמוך"]) ∧
    (needsNearby «rabbi-shimon-b-lakish» b = !b ∧ liable «rabbi-shimon-b-lakish» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LeavenNearTheSlaughterer
