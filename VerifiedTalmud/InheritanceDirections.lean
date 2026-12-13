import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 108a:4. The Mishnah contrasts reciprocal, one-way and absent inheritance routes.
MODEL: Represent the two directions by bits. Reversing perspective exchanges the two bits without deciding priority among heirs.
-/
namespace Talmud.InheritanceDirections
open Catalog

def classify (takes gives : Nat) := takes≤1 ∧ gives≤1

theorem asymmetry (a b : Nat) (h : classify a b) :
    a≠b ↔ a+b=1 := by
  simp [classify] at * <;> omega

theorem invariant (a b c d : Nat) (h : classify a b) (k : classify c d) (s : a+b=c+d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  simp [classify] at * <;> omega

end Talmud.InheritanceDirections
