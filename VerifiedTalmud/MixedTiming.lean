import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 5:3:4. Eleazar distinguishes mixture from the outset from later mixture. Section 6 asks why separability should matter.
MODEL: There is always a qualified group. Count additional unqualified persons from the outset and later, with no removals.
-/
namespace Talmud.MixedTiming
open Catalog

def valid (v : Person) (early _late : Nat) :=
  v = «rabbi-elazar-b-pedat» ∧ early=0

theorem indistinguishable (total : Nat) :
    (∃ a b c d, a+b=total ∧ c+d=total ∧
      valid «rabbi-elazar-b-pedat» a b ∧ ¬ valid «rabbi-elazar-b-pedat» c d) ↔
    0<total := by
  constructor
  · rintro ⟨a,b,c,d,h,k,w,z⟩
    simp [valid] at *; omega
  · intro h
    exact ⟨0,total,total,0, by omega, by omega, by simp [valid], by simp [valid]; omega⟩

theorem noFinalRule (f : Nat → Prop) :
    ¬ ∀ a b, valid «rabbi-elazar-b-pedat» a b ↔ f (a+b) := by
  intro h
  have h₀ := h 0 1
  have h₁ := h 1 0
  simp [valid] at *
  exact h₁ h₀

end Talmud.MixedTiming
