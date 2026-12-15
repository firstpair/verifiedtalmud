import VerifiedTalmud.Catalog
/-! 21b:1–2. Use a common year indexed from Nisan at zero. Distinguish witness travel on Shabbat from messenger dispatch. Assume the two named months are among six distinct dispatch months. The numerical comparison does not identify the two travel rules. -/
namespace Talmud.TheTwoMonthsAndTheSixMissions
open Catalog

def paragraph1 : List String := ["מתני׳", "על", "שני", "חדשים", "מחללין", "את", "השבת", "על", "ניסן", "ועל", "תשרי", "שבהן", "שלוחין", "יוצאין", "לסוריא", "ובהן", "מתקנין", "את", "המועדות", "וכשהיה", "בית", "המקדש", "קיים", "מחללין", "אף", "על", "כולן", "מפני", "תקנת", "הקרבן:"]
def paragraph2 : List String := ["גמ׳", "על", "ב'", "חדשים", "ותו", "לא", "ורמינהו", "על", "ו'", "חדשים", "השלוחין", "יוצאין"]

def words : List String := paragraph1 ++ paragraph2
abbrev overrideAllowed (temple : Bool) (month : Fin 12) := temple = true ∨ month.val = 0 ∨ month.val = 6

theorem textualCase (m : Fin 12) :
    ((words.drop 7).take 4 = ["על", "ניסן", "ועל", "תשרי"] ∧
     (words.drop 19).take 8 = ["וכשהיה", "בית", "המקדש", "קיים", "מחללין", "אף", "על", "כולן"]) ∧
    ((overrideAllowed true m ∧ ¬ overrideAllowed false m) ↔ m.val ≠ 0 ∧ m.val ≠ 6) := by
  refine ⟨by decide, ?_⟩
  simp [overrideAllowed]

theorem consequence (extra : Nat) :
    ((words.drop 31).take 11 = ["על", "ב'", "חדשים", "ותו", "לא", "ורמינהו", "על", "ו'", "חדשים", "השלוחין", "יוצאין"]) ∧
    (2 + extra = 6 → extra = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheTwoMonthsAndTheSixMissions
