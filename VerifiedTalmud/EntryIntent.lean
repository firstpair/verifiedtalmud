import VerifiedTalmud.Catalog

namespace Talmud.EntryIntent
open Catalog
set_option autoImplicit false

def intent (p : Person) (e i : Prop) := p=«rav-sheshet» ∧ (¬e ∧ i)

theorem uniform (e i : Prop) (h : intent «rav-sheshet» e i) : ¬(i → e) ∧ ¬(¬e → ¬i) := by
  unfold intent at *
  grind

theorem screen (e i : Prop) (a : Prop) (h : intent «rav-sheshet» e i) : ((a ∧ i) ↔ a) ∧ ¬(a ∧ e) := by
  unfold intent at *
  grind

end Talmud.EntryIntent
