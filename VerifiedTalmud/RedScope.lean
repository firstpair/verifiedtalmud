import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 46b:5-7. Rava initially distinguishes partial from complete redness. The objection challenges the asymmetry under either comparison.
MODEL: Measure positive affected parts on a fixed scale. This tests the initial distinction only.
-/
namespace Talmud.RedScope
open Catalog

def test (v : Person) (total affected : Nat) := v=«rava» ∧ 0<affected ∧ affected<total

theorem room (n : Nat) :
    (∃ a, test «rava» n a) ↔ 1<n := by
  constructor
  · rintro ⟨a,h⟩; simp [test] at h; omega
  · intro h; exact ⟨1,by simp [test,h]⟩

theorem flip (n a b : Nat) (h : test «rava» n a) (k : a+b≤n) :
    ¬test «rava» n (a+b) ↔ b=n-a := by
  simp [test] at * <;> omega

end Talmud.RedScope
