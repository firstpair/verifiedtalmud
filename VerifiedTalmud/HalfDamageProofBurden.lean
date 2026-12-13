import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 15b:9-10. Resh Lakish’s equal-population damages application separates the undisputed half from the half requiring proof.
MODEL: Assume successful proof yields the full award, otherwise only the undisputed half, in integral units.
-/
namespace Talmud.HalfDamageProofBurden
open Catalog

def test (v : Person) (p : Prop) (h x : Nat) := v=«rabbi-shimon-b-lakish» ∧ (((¬p ∧ x=h) ∨ (p ∧ x=2*h)))

theorem criterion (h x : Nat) :
    test «rabbi-shimon-b-lakish» True h x ∧ test «rabbi-shimon-b-lakish» False h x ↔ h=0 ∧ x=0 := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) (h x : Nat) (q : test «rabbi-shimon-b-lakish» p h x) (k : h<x) :
    p ∧ x-h=h := by
  simp [test] at * <;> grind

end Talmud.HalfDamageProofBurden
