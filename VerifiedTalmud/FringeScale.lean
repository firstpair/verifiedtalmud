import VerifiedTalmud.Catalog

namespace Talmud.FringeScale
open Catalog
set_option autoImplicit false

def lengthInFingers (p : Person) (whole fingers : Nat) :=
  p = «rabbah-b-nachmani» ∧ fingers = 4*whole

theorem convert (n h : Nat) : lengthInFingers «rabbah-b-nachmani» h (3*n) ↔
    ∃ k : Nat, n=4*k ∧ h=3*k := by
  unfold lengthInFingers
  constructor
  · intro h₁
    exact ⟨n/4,by omega,by omega⟩
  · rintro ⟨k,h₁,h₂⟩
    exact ⟨rfl,by omega⟩

theorem surplus (n h f : Nat) (x : lengthInFingers «rabbah-b-nachmani» h f) (y : f = 4*n) :
    f - 3*n = h ∧ (3*n + h = f) := by
  unfold lengthInFingers at *
  grind

end Talmud.FringeScale
