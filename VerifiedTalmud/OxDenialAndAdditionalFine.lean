import VerifiedTalmud.Catalog
/-! 36b:15. Take the oath and its falsity as given, and use a positive ox value. Full denial withholds the principal recoverable on admission. After theft is admitted, only an additional penalty is disputed. Exclude penalties from the measure of ordinary principal denied by this oath. -/
namespace Talmud.OxDenialAndAdditionalFine
open Catalog

def words : List String := ["גנבת", "את", "שורי", "והוא", "אומר", "לא", "גנבתי", "משביעך", "אני", "ואמר", "אמן", "חייב", "גנבתי", "אבל", "לא", "טבחתי", "ולא", "מכרתי", "משביעך", "אני", "ואמר", "אמן", "פטור"]

def ordinaryAmountDenied (admitsTheft : Bool) (principal : Nat) :=
  if admitsTheft then 0 else principal

theorem textualCase (value : Nat) (h : 0 < value) :
    ((words.drop 0).take 7 = ["גנבת", "את", "שורי", "והוא", "אומר", "לא", "גנבתי"] ∧
     (words.drop 7).take 5 = ["משביעך", "אני", "ואמר", "אמן", "חייב"]) ∧
    (0 < ordinaryAmountDenied false value) := by
  refine ⟨by decide, ?_⟩
  exact h

theorem consequence (value : Nat) :
    ((words.drop 12).take 6 = ["גנבתי", "אבל", "לא", "טבחתי", "ולא", "מכרתי"] ∧
     (words.drop 18).take 5 = ["משביעך", "אני", "ואמר", "אמן", "פטור"]) ∧
    (ordinaryAmountDenied true value = 0 ∧ (ordinaryAmountDenied false value = 0 ↔ value = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [ordinaryAmountDenied]

end Talmud.OxDenialAndAdditionalFine
