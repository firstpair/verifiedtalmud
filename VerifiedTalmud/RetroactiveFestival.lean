import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 7:10:1-2. A visit after Passover can affect earlier benefit through a condition extending to Sukkot.
MODEL: Use exclusive festival cutoffs and disregard the differing direction of benefit in the translation.
-/
namespace Talmud.RetroactiveFestival
open Catalog

def breach (passover festival benefit visit : Nat) := benefit<passover ∧ visit<festival

theorem criterion (p f b v : Nat) (h : p≤v) :
    breach p f b v ↔ b<p ∧ v-p<f-p := by
  simp [breach] at * <;> grind

theorem boundary (p f b v k : Nat) (h : breach p f b v) :
    breach p f (b+k) (v+k) ↔ k<min (p-b) (f-v) := by
  simp [breach] at * <;> grind

end Talmud.RetroactiveFestival
