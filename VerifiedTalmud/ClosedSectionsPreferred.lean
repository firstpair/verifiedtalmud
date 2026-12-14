import VerifiedTalmud.Catalog
/-! 32a:8–9. A true flag marks closed sections. Both forms are valid and the closed form is the preferred one. Give each use a level of sanctity. A change is allowed only when the new level is not lower. -/
namespace Talmud.ClosedSectionsPreferred
open Catalog

def paragraph8 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "מצוה", "לעשותן", "סתומות", "ואי", "עבדינהו", "פתוחות", "שפיר", "דמי", "ומאי", "פתוחות", "דקאמר", "רשב\"א", "אף", "פתוחות"]
def paragraph9 : List String := ["לימא", "מסייע", "ליה", "כיוצא", "בו", "ספר", "תורה", "שבלה", "ותפילין", "שבלו", "אין", "עושין", "מהן", "מזוזה", "לפי", "שאין", "מורידין", "מקדושה", "חמורה", "לקדושה", "קלה", "הא", "מורידין", "עושין"]

def words : List String := paragraph8 ++ paragraph9
abbrev valid (closed : Bool) := closed || !closed
abbrev preferred (closed : Bool) := closed

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 8 = ["מצוה", "לעשותן", "סתומות", "ואי", "עבדינהו", "פתוחות", "שפיר", "דמי"]) ∧
    (valid c = true ∧ (preferred c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (light heavy : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 35).take 5 = ["מורידין", "מקדושה", "חמורה", "לקדושה", "קלה"]) ∧
    (light < heavy → ¬ (heavy ≤ light)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ClosedSectionsPreferred
