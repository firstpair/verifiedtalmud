import VerifiedTalmud.Catalog

namespace Talmud.FieldIntimation
open Catalog
set_option autoImplicit false

def peah (p : Person) (e h : Prop) (a b n : Nat) := p=«rav-pappa» ∧ (a+b≤n ∧ (e ∨ h))

theorem uncertain (a b n : Nat) : (peah «rav-pappa» False True a b n ∧ ¬peah «rav-pappa» False False a b n) ↔ a+b≤n := by
  unfold peah at *
  grind

theorem whole (a b n : Nat) (x : peah «rav-pappa» True True a b n) (y : ¬peah «rav-pappa» True True a (b+1) n) : a+b=n ∧ peah «rav-pappa» True False a b n := by
  unfold peah at *
  grind

end Talmud.FieldIntimation
