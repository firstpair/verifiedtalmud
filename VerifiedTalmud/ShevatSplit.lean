import VerifiedTalmud.Catalog

namespace Talmud.ShevatSplit
open Catalog
set_option autoImplicit false

def dates (p : Person) (t v s : Nat) := p=«rabbi-yaakov-b-acha» ∧ (t<s ∧ v<s)

theorem window (t v s : Nat) (x : dates «rabbi-yaakov-b-acha» t v s) : (¬(v<t) ↔ t≤v ∧ v<s) ∧ (v<t → v<s) := by
  unfold dates at *
  grind

theorem delay (t v s k : Nat) (x : dates «rabbi-yaakov-b-acha» t v s) : (dates «rabbi-yaakov-b-acha» t (v+k) s ↔ k<s-v) ∧ (s-v≤s-t ↔ t≤v) := by
  unfold dates at *
  grind

end Talmud.ShevatSplit
