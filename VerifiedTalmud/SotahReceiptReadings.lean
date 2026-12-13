import VerifiedTalmud.Catalog
/-! 7b:14. Two answers to the inference about receipts. -/
namespace Talmud.SotahReceiptReadings
open Catalog

def words : List String := ["אמר", "אביי", "תני", "מקרעת", "א\"ל", "רבא", "והא", "שוברת", "קתני", "אלא", "אמר", "רבא", "במקום", "שאין", "כותבין", "כתובה", "עסקינן"]

def answer (p : Person) : Option (String × Bool) :=
  if p = «abaye» then some (words[3]!,true)
  else if p = «rava» then some (words[7]!,false) else none
theorem contrast : answer «abaye» = some ("מקרעת",true) ∧ answer «rava» = some ("שוברת",false) ∧
    words.drop 12 = ["במקום","שאין","כותבין","כתובה","עסקינן"] := by decide
theorem paper (p : Person) (v : String) (written : Bool)
    (h : answer p = some (v,written)) :
    (v = "מקרעת" ↔ written = true) ∧ (v = "שוברת" ↔ written = false) := by
  unfold answer at h
  split at h
  · have e : words[3]! = "מקרעת" := by decide
    simp [e] at h
    obtain ⟨rfl,rfl⟩ := h
    decide
  · split at h
    · have e : words[7]! = "שוברת" := by decide
      simp [e] at h
      obtain ⟨rfl,rfl⟩ := h
      decide
    · contradiction

end Talmud.SotahReceiptReadings
