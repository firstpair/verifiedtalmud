import VerifiedTalmud.Catalog
/-! 7b:14. The objection to a headcount reading of the verse cited by Reish Lakish takes the sand as a bound on all Israel. Under that reading the righteous subset cannot exceed it. Keeping the subset relation, an excess of any positive size would force at least as large an excess for the whole under the numerical reading. -/
namespace Talmud.ReshLakishSandBound
open Catalog

def words : List String := ["רבי", "יהודה", "נשיאה", "רמא", "דשורא", "אדרבנן", "אמר", "ריש", "לקיש", "רבנן", "לא", "צריכי", "נטירותא", "דכתיב", "(תהלים", "קלט,", "יח)", "אספרם", "מחול", "ירבון", "אספרם", "למאן", "אילימא", "לצדיקים", "דנפישי", "מחלא", "השתא", "כולהו", "ישראל", "כתיב", "בה", "(בראשית", "כב,", "יז)", "כחול", "אשר", "על", "שפת", "הים", "צדיקים", "עצמם", "מחול", "ירבון"]

def figurativeBound (subset people sand : Nat) := subset ≤ people ∧ people ≤ sand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (just allPeople sand : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 5 = ["השתא", "כולהו", "ישראל", "כתיב", "בה"] ∧
     (words.drop 34).take 9 = ["כחול", "אשר", "על", "שפת", "הים", "צדיקים", "עצמם", "מחול", "ירבון"]) ∧
    (figurativeBound just allPeople sand → ¬ sand < just) := by
  refine ⟨by decide, ?_⟩
  unfold figurativeBound
  omega

theorem consequence (j p sand k : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 6 = ["אספרם", "למאן", "אילימא", "לצדיקים", "דנפישי", "מחלא"] ∧
     (words.drop 39).take 4 = ["צדיקים", "עצמם", "מחול", "ירבון"]) ∧
    (j ≤ p → 0 < k → j = sand + k → p - sand ≥ k ∧ ¬ figurativeBound j p sand) := by
  refine ⟨by decide, ?_⟩
  unfold figurativeBound
  omega

end Talmud.ReshLakishSandBound
