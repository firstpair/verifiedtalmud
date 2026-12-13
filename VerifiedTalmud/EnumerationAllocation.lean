import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 3b:1-3. The Gemara assigns the two exclusions on Rav’s reading differently depending on acceptance of Rav Asi’s addition.
MODEL: One slot rejects the other addition when necessary. Assign remaining slots to refusal and remarriage, without choosing between them.
-/
namespace Talmud.EnumerationAllocation
open Catalog

def test (v : Person) (agrees refusal remarriage : Nat) := v=«rav» ∧ agrees≤1 ∧ refusal≤1 ∧ remarriage≤1 ∧ refusal+remarriage=1+agrees

theorem criterion (a f r : Nat) (h : test «rav» a f r) :
    a=1 ↔ f=1 ∧ r=1 := by
  simp [test] at * <;> grind

theorem boundary (a f r : Nat) (h : test «rav» a f r) :
    a=0 ↔ (f=1 ∧ r=0) ∨ (f=0 ∧ r=1) := by
  simp [test] at * <;> grind

end Talmud.EnumerationAllocation
