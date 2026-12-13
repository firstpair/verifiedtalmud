import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 87a:5. Sheshet explains acquisition of all the flax by express authorization to improve any amount of land.
MODEL: Assume authorized clearing in integral units of an attached crop. Compare the transferred quantity with what was physically detached.
-/
namespace Talmud.FlaxClearing
open Catalog

def acquired (v : Person) (n detached : Nat) :=
  if v=«rav-sheshet» ∧ 0<detached then n else 0

theorem excess (n x : Nat) :
    x<acquired «rav-sheshet» n x ↔ 0<x ∧ x<n := by
  simp [acquired]; split <;> omega

theorem marginal (n x : Nat) (h : x<n) :
    acquired «rav-sheshet» n (x+1)-acquired «rav-sheshet» n x=n ↔ x=0 := by
  simp [acquired]; split <;> omega

end Talmud.FlaxClearing
