import VerifiedTalmud.Catalog
/-! 53b:9. The sons of Rabbi Ḥiyya, named here only as his sons, require inspection of the flesh by the intestines. The first flag marks clawing, the second reddened flesh found there. They are not linked because the Hebrew does not name them. The statement names one place, the flesh by the intestines. -/
namespace Talmud.ClawedAnimalInspectedAtIntestines
open Catalog

def words : List String := ["אמרי", "בני", "רבי", "חייא", "דרוסה", "שאמרו", "צריכה", "בדיקה", "כנגד", "בני", "מעיים"]

abbrev tereifa (clawed reddened : Bool) := clawed && reddened
abbrev inspectionPlaces (intestines extra : Nat) : Nat := intestines + extra

theorem textualCase (r c : Bool) :
    ((words.drop 4).take 7 = ["דרוסה", "שאמרו", "צריכה", "בדיקה", "כנגד", "בני", "מעיים"]) ∧
    (tereifa true true = true ∧ tereifa false r = false ∧ tereifa c false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence (i e : Nat) :
    ((words.drop 6).take 5 = ["צריכה", "בדיקה", "כנגד", "בני", "מעיים"]) ∧
    (i = 1 → e = 0 → inspectionPlaces i e = 1) := by
  refine ⟨by decide, ?_⟩
  unfold inspectionPlaces
  omega

end Talmud.ClawedAnimalInspectedAtIntestines
