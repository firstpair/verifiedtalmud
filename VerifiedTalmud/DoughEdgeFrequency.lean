import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 45b:6-7. Rav Ashi counts the rim outside the kneading area despite occasional drips.
MODEL: Compare a threshold based on any contact with one based on ordinary use. Model occasional as positive but below an unspecified normal-use count.
-/
namespace Talmud.DoughEdgeFrequency
open Catalog

def test (v : Person) (o : Prop) (x n : Nat) := v=«rav-ashi» ∧ ((o ∧ x<n ∨ ¬o ∧ x=0))

theorem criterion (x n : Nat) :
    test «rav-ashi» True x n ∧ ¬test «rav-ashi» False x n ↔ 0<x ∧ x<n := by
  simp [test] at * <;> grind

theorem boundary (x n k : Nat) (h : test «rav-ashi» True x n) :
    test «rav-ashi» True (x+k) n ↔ k<n-x := by
  simp [test] at * <;> grind

end Talmud.DoughEdgeFrequency
