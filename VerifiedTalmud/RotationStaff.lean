import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 7a:15. Rav Sheshet cites two teams of four for replacing the arrangements and bowls.
MODEL: Model simultaneous staffing of this example, with two persons per duty. No conclusion about the separate legal analogy.
-/
namespace Talmud.RotationStaff
open Catalog

def test (v : Person) (arrangements bowls : Nat) := v=«rav-sheshet» ∧ 4≤arrangements ∧ 4≤bowls

theorem minimum (a b : Nat) (h : test «rav-sheshet» a b) :
    8≤a+b ∧ (a+b=8 ↔ a=b ∧ a=4) := by
  simp [test] at * <;> omega

theorem flexible (a b : Nat) :
    (∃ k, k≤a ∧ test «rav-sheshet» (a-k) (b+k)) ↔ 4≤a ∧ 8≤a+b := by
  constructor
  · rintro ⟨k,h,q⟩; unfold test at q; omega
  · intro h; exact ⟨4-b,by omega,by simp [test]; omega⟩

end Talmud.RotationStaff
