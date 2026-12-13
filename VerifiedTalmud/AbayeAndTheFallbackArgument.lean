import VerifiedTalmud.Catalog
/-! 42b:12. Model the first ground as sufficient and the alternative as subject to a scriptural exception. Changing the exception matters exactly when the first ground is absent and the alternative applies. Requiring the modeled exemption to survive either value of the disputed exception singles out the first ground. -/
namespace Talmud.AbayeAndTheFallbackArgument
open Catalog

def words : List String := ["ואביי", "חדא", "ועוד", "קאמר", "חדא", "דטומאה", "בלועה", "היא", "ועוד", "אפילו", "אם", "תמצי", "לומר", "טומאת", "בית", "הסתרים", "היא", "אינה", "מטמאה", "אלא", "שגזרת", "הכתוב", "היא"]

def exemption (swallowed hidden exceptionRule : Bool) := swallowed || (hidden && !exceptionRule)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["ואביי"]) else
  false

theorem textualCase (s h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 4 = ["חדא", "דטומאה", "בלועה", "היא"] ∧
     (words.drop 9).take 8 = ["אפילו", "אם", "תמצי", "לומר", "טומאת", "בית", "הסתרים", "היא"] ∧
     (words.drop 19).take 4 = ["אלא", "שגזרת", "הכתוב", "היא"]) ∧
    (exemption s h true ≠ exemption s h false ↔ s = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence (s h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 3 = ["חדא", "ועוד", "קאמר"] ∧
     (words.drop 16).take 3 = ["היא", "אינה", "מטמאה"] ∧
     (words.drop 19).take 4 = ["אלא", "שגזרת", "הכתוב", "היא"]) ∧
    ((exemption s h true = true ∧ exemption s h false = true) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.AbayeAndTheFallbackArgument
