import VerifiedTalmud.Catalog
/-! 27a:7–8. The number counts witnesses, and even a single slave counts as one; the flag marks a woman testifying about herself, who is not believed. The first flag marks peacetime, the second an open barrel. In wartime both open and sealed barrels are permitted, since the soldiers had no leisure to pour libations. -/
namespace Talmud.WitnessesForTheCaptiveCity
open Catalog

def paragraph7 : List String := ["מתני׳", "עיר", "שכבשוה", "כרכום", "כל", "כהנות", "שנמצאו", "בתוכה", "פסולות", "ואם", "יש", "להן", "עדים", "אפילו", "עבד", "אפי'", "שפחה", "הרי", "אלו", "נאמנין", "ואין", "נאמן", "אדם", "על", "ידי", "עצמו:"]
def paragraph8 : List String := ["גמ׳", "ורמינהו", "בלשת", "שבאה", "לעיר", "בשעת", "שלום", "חביות", "פתוחות", "אסורות", "סתומות", "מותרות", "בשעת", "מלחמה", "אלו", "ואלו", "מותרות", "לפי", "שאין", "פנאי", "לנסך"]

def words : List String := paragraph7 ++ paragraph8
abbrev believed (witnesses : Nat) (self : Bool) : Bool := decide (1 ≤ witnesses) && !self
abbrev wineForbidden (peacetime opened : Bool) : Bool := peacetime && opened

theorem textualCase  :
    ((words.drop 13).take 2 = ["אפילו", "עבד"]) ∧
    (believed 1 false = true ∧ believed 1 true = false ∧ believed 0 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    ((words.drop 38).take 9 = ["בשעת", "מלחמה", "אלו", "ואלו", "מותרות", "לפי", "שאין", "פנאי", "לנסך"]) ∧
    (wineForbidden false o = false ∧ wineForbidden true true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WitnessesForTheCaptiveCity
