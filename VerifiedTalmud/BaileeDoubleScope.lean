import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 57b:3-5. Rav Yosef distinguishes all relevant theft claims from the paid custodian’s single exceptional class.
MODEL: Follow the proposed reading under challenge and aggregate false claims already satisfying other conditions. Compare extra payment only.
-/
namespace Talmud.BaileeDoubleScope
open Catalog

def test (v : Person) (paid : Prop) (general exceptional extra : Nat) := v=«rav-yosef-b-chiyya» ∧ ((paid ∧ extra=exceptional) ∨ (¬paid ∧ extra=general+exceptional))

theorem difference (g e a b : Nat) (h : test «rav-yosef-b-chiyya» False g e a) (k : test «rav-yosef-b-chiyya» True g e b) :
    a-b=g ∧ b≤a := by
  simp [test] at * <;> grind

theorem uniform (g e x : Nat) :
    (test «rav-yosef-b-chiyya» True g e x ∧ test «rav-yosef-b-chiyya» False g e x) ↔ g=0 ∧ x=e := by
  simp [test] at * <;> grind

end Talmud.BaileeDoubleScope
