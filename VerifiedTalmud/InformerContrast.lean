import VerifiedTalmud.Catalog

namespace Talmud.InformerContrast
open Catalog
set_option autoImplicit false

def generation (p : Person) (r i s : Prop) := p=«king-david» ∧ r ∧ i ∧ ¬s ∨ p=«ahab» ∧ ¬r ∧ ¬i ∧ s

theorem contrast (r i s a b c : Prop) (x : generation «king-david» r i s) (y : generation «ahab» a b c) : ¬(r → s) ∧ ¬(c → a) ∧ (s ↔ ¬c) := by
  have distinct : «king-david» ≠ «ahab» := by decide
  unfold generation at *
  grind

theorem association (q : Person) (r i s : Prop) (x : generation q r i s) : (s ↔ ¬i) ∧ (r ↔ i) ∧ (q=«ahab» ↔ s) := by
  have distinct : «king-david» ≠ «ahab» := by decide
  unfold generation at *
  grind

end Talmud.InformerContrast
