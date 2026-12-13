import VerifiedTalmud.Catalog
/-! 19a:2. Check which omission is fatal, holding all other conditions fixed. -/
namespace Talmud.FirstFruitConditions
open Catalog

def words : List String := ["אמר", "רב", "ששת", "בכורים", "הנחה", "מעכבת", "בהן", "קרייה", "אין", "מעכבת", "בהן"]

def sufficient (p : Person) (laid spoken : Bool) :=
  p = «rav-sheshet» ∧ laid = true ∧ (spoken = true ∨ words[8]? = some "אין")
theorem oral (a b : Bool) : sufficient «rav-sheshet» a b ↔ sufficient «rav-sheshet» a (!b) := by
  simp [sufficient,words]
theorem asymmetric (a b : Bool) :
    (sufficient «rav-sheshet» a b ∧ ¬ sufficient «rav-sheshet» b a) ↔ a = true ∧ b = false := by
  cases a <;> cases b <;> simp [sufficient,words]

end Talmud.FirstFruitConditions
