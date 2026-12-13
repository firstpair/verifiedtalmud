import VerifiedTalmud.Catalog

namespace Talmud.TractateCounts
open Catalog
set_option autoImplicit false

def count (p : Person) (m : Prop) (e n : Nat) := p=«rav-pappa» ∧ ((m ∧ n=4+e) ∨ (¬m ∧ n=4))

theorem compare (e x y : Nat) (x1 : count «rav-pappa» True e x) (y1 : count «rav-pappa» False e y) : x-y=e ∧ (x=y ↔ e=0) := by
  unfold count at *
  grind

theorem infer (m : Prop) (e n : Nat) (a : count «rav-pappa» m e n) (h : 4<n) : m ∧ e=n-4 ∧ ¬count «rav-pappa» False e n := by
  unfold count at *
  grind

end Talmud.TractateCounts
