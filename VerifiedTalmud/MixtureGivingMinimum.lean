import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:4:14. Rabbi requires a giving from each purification offering while the Sages allow a single giving from the mixture.
MODEL: Compare quantities on a common discrete scale with a positive reference giving. Require actual contributions from both. The Sages’ case models sufficient total volume only.
-/
namespace Talmud.MixtureGivingMinimum
open Catalog

def test (v : Person) (pooled : Prop) (x y unit : Nat) := v=«rabi» ∧ 0<x ∧ 0<y ∧ ((pooled ∧ unit≤x+y) ∨ (¬pooled ∧ unit≤x ∧ unit≤y))

theorem criterion (x y u : Nat) (h : test «rabi» True x y u) :
    ¬test «rabi» False x y u ↔ x<u ∨ y<u := by
  simp [test] at * <;> grind

theorem boundary (x y u : Nat) (h : test «rabi» False x y u) (k : x+y≤2*u) :
    x=u ∧ y=u := by
  simp [test] at * <;> grind

end Talmud.MixtureGivingMinimum
