import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 23a:4. Rabbi’s treatment of the remaining sin offering is contrasted with the Sages’ condition that recovery follow atonement.
MODEL: Let d denote replacement, f finding the first and a atonement. Model the conflict when the first is recovered while both are available. Exclude simultaneous events and assume availability until atonement.
-/
namespace Talmud.RecoveryBeforeAtonement
open Catalog

def test (v : Person) (d f a : Nat) := v=«rabi» ∧ (d<f ∧ f<a)

theorem criterion (d f a : Nat) :
    test «rabi» d f a ↔ d<f ∧ 0<a-f := by
  simp [test] at * <;> grind

theorem boundary (d a : Nat) :
    (∃ f : Nat, test «rabi» d f a) ↔ d+2≤a := by
  simp [test]
  constructor
  · rintro ⟨f, h, k⟩
    omega
  · intro h
    exact ⟨d+1, by omega, by omega⟩

end Talmud.RecoveryBeforeAtonement
