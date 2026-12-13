import VerifiedTalmud.Catalog

namespace Talmud.SimultaneousMoisture
open Catalog
set_option autoImplicit false

def harvest (p : Person) (a b c : Nat) (m : Prop) := p=«rav-zera» ∧ (a≤b ∧ (c≤b ∨ m))

theorem contrast (a b c : Nat) (m : Prop) (h : a≤b) : (harvest «rav-zera» a b c m ∧ ¬ harvest «rav-zera» a b c False) ↔ m ∧ b-a<c-a := by
  unfold harvest at *
  grind

theorem later (a b c d : Nat) (m : Prop) (x : harvest «rav-zera» a b d m) (h : c≤d) (k : ¬ harvest «rav-zera» a b c False) : m ∧ harvest «rav-zera» a b c m ∧ ¬ harvest «rav-zera» a b d False := by
  unfold harvest at *
  grind

end Talmud.SimultaneousMoisture
