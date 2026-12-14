import VerifiedTalmud.Catalog
/-! 66b:3. The flag records that the goat is sick. The teaching about the Sabbath has practical force only in the case Rav Sheshet names. -/
namespace Talmud.SickEscortCarried
open Catalog

def words : List String := ["עתי", "ואפילו", "בשבת", "למאי", "הלכתא", "אמר", "רב", "ששת", "לומר", "שאם", "היה", "חולה", "מרכיבו", "על", "כתפו"]

abbrev carried (sick : Bool) := sick

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 7).take 1 = ["ששת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 9).take 6 = ["שאם", "היה", "חולה", "מרכיבו", "על", "כתפו"]) ∧
    (carried s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 5 = ["עתי", "ואפילו", "בשבת", "למאי", "הלכתא"]) ∧
    (carried a ≠ carried b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SickEscortCarried
