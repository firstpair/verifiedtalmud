import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 111b:17-18. Rava invokes Rav’s initial eligibility principle and the discussion appeals to even one day of overlapping lives.
MODEL: Model the proposed permanent bar and the verse-based rejection of permanent exclusion in the case at issue. Compare positive overlap with later eligibility, assuming other conditions remain fixed.
-/
namespace Talmud.InitialEligibilityPersistence
open Catalog

def test (v w : Person) (a b : Prop) (n : Nat) := v=«rava» ∧ w=«rav» ∧ ((¬a → ¬b) ∧ (0<n → b))

theorem criterion (a b : Prop) (n : Nat) (q : test «rava» «rav» a b n) (h : 0<n) :
    a ∧ b := by
  simp [test,«rava»,«rav»] at * <;> grind

theorem boundary (a : Prop) :
    test «rava» «rav» a False 0 ∧ ¬test «rava» «rav» a True 0 ↔ ¬a := by
  simp [test,«rava»,«rav»] at * <;> grind

end Talmud.InitialEligibilityPersistence
