import VerifiedTalmud.Catalog
/-! 16a:16. Within a list confined to distinctive grounds of release, an unlisted item counts as a relevant omission only if it lacks a parallel in the male case. Assume one omission already. A proposed shared item contributes nothing to the number of distinctive omissions, whether mentioned or left out. -/
namespace Talmud.TheRejectedSecondOmission
open Catalog

def words : List String := ["מאי", "שייר", "דהאי", "שייר", "שייר", "מיתת", "האדון", "אי", "משום", "מיתת", "האדון", "לאו", "שיורא", "הוא", "דכיון", "דאיכא", "נמי", "באיש", "לא", "קתני"]

abbrev omitted174 (shared listed : Bool) := !shared && !listed

theorem textualCase (s : Bool) :
    ((words.drop 4).take 3 = ["שייר", "מיתת", "האדון"] ∧
     (words.drop 7).take 7 = ["אי", "משום", "מיתת", "האדון", "לאו", "שיורא", "הוא"]) ∧
    (omitted174 s false = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    ((words.drop 14).take 6 = ["דכיון", "דאיכא", "נמי", "באיש", "לא", "קתני"]) ∧
    (omitted174 true l = false ∧ omitted174 false false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheRejectedSecondOmission
