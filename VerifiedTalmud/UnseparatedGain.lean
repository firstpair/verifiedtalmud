import VerifiedTalmud.Catalog

namespace Talmud.UnseparatedGain
open Catalog
set_option autoImplicit false

def net (p : Person) (v g k : Nat) := (p=«rav-zevid» ∧ k=v+g) ∨ (p=«rav-pappa» ∧ k=v)

theorem difference (v g a b : Nat) (x : net «rav-zevid» v g a) (y : net «rav-pappa» v g b) : a-b=g ∧ (a=b ↔ g=0) := by
  have distinct : «rav-zevid» ≠ «rav-pappa» := by decide
  unfold net at *
  grind

theorem diagnose (v g k : Nat) (x : net «rav-zevid» v g k ∨ net «rav-pappa» v g k) (h : k>v) : g>0 ∧ ¬net «rav-pappa» v g k ∧ k=v+g := by
  have distinct : «rav-zevid» ≠ «rav-pappa» := by decide
  unfold net at *
  grind

end Talmud.UnseparatedGain
