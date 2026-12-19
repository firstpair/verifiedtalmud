import VerifiedTalmud.Catalog
/-! 9a:1. Count occurrences of the one atonement under discussion. Once the inner presentation has supplied it, no second occurrence by the outer presentation fits the stated annual limit. Even when the motivating impurity occurs in between, count both presentations in the same year. One in each would violate the cap. Distinct atonements are outside this count. -/
namespace Talmud.OneAtonementInTheYear
open Catalog

def words : List String := ["אלא", "אחת", "בשנה:"]

def context8bp10 : List String := ["ונכפר", "חיצון", "אדידיה", "ואמאי", "דעביד", "פנימי", "נפקא", "מינה", "לטומאה", "דאירעה", "בין", "זה", "לזה", "אמר", "קרא", "(שמות", "ל,", "י)", "אחת", "בשנה", "כפרה", "זו", "לא", "תהא"]
def once (inner outer : Nat) := decide (inner+outer ≤ 1)

theorem textualCase (n : Nat) :
    ((words.drop 0).take 3 = ["אלא", "אחת", "בשנה:"]) ∧
    (((context8bp10.drop 8).take 5 = ["לטומאה", "דאירעה", "בין", "זה", "לזה"] ∧ (context8bp10.drop 18).take 6 = ["אחת", "בשנה", "כפרה", "זו", "לא", "תהא"]) ∧ (once 1 n = true ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [once] <;> omega

theorem consequence  :
    ((words.drop 1).take 2 = ["אחת", "בשנה:"]) ∧
    (((context8bp10.drop 8).take 5 = ["לטומאה", "דאירעה", "בין", "זה", "לזה"] ∧ (context8bp10.drop 18).take 6 = ["אחת", "בשנה", "כפרה", "זו", "לא", "תהא"]) ∧ (once 1 0 = true ∧ once 1 1 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneAtonementInTheYear
