import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 7a:2. Rabbi Ammi answers the missing marriage document objection by providing movable security.
MODEL: Use the English explanation that the security covers the ketubah amount k. Compare a written document d and alternative sufficient security s with respect only to this objection.
-/
namespace Talmud.MovableSecurityGap
open Catalog

def test (v : Person) (d : Prop) (k s : Nat) := v=«rabbi-ammi» ∧ (d ∨ k≤s)

theorem criterion (k s : Nat) :
    test «rabbi-ammi» True k s ∧ ¬test «rabbi-ammi» False k s ↔ s<k := by
  simp [test] at * <;> grind

theorem boundary (k s x : Nat) :
    test «rabbi-ammi» False k (s+x) ↔ k-s≤x := by
  simp [test] at * <;> grind

end Talmud.MovableSecurityGap
