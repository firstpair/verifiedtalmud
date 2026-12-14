import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 61b:13-15. Rabbi Abbahu and Rava distinguish the classes of interest before the heir argument.
MODEL: Reconstruct the inference from exemption of heirs for fixed interest to exemption for lesser interest. Assume the asserted ordering of severity applies to the return requirement.
-/
namespace Talmud.InterestInheritanceExtension
open Catalog

def test (v w : Person) (f l : Prop) := v=«rabbi-abahu» ∧ w=«rava» ∧ ((f → l))

theorem criterion (f l : Prop) (h : test «rabbi-abahu» «rava» f l) :
    (f ∧ ¬l → False) ∧ (test «rabbi-abahu» «rava» l f ↔ (f ↔ l)) := by
  simp [test,«rabbi-abahu»,«rava»] at * <;> grind

theorem boundary (l : Prop) :
    test «rabbi-abahu» «rava» True l ∧ test «rabbi-abahu» «rava» False l ↔ l := by
  simp [test,«rabbi-abahu»,«rava»] at * <;> grind

end Talmud.InterestInheritanceExtension
