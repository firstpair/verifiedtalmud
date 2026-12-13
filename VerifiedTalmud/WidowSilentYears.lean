import VerifiedTalmud.Catalog

namespace Talmud.WidowSilentYears
open Catalog
set_option autoImplicit false

def silence (p : Person) (y : Nat) (s a b : Prop) := p=«rabbi-ila-jerusalem» ∧ ((a ↔ y>25) ∧ (b ↔ a ∧ ¬s))

theorem exception (y : Nat) (s a b : Prop) (h : silence «rabbi-ila-jerusalem» y s a b) : (a ∧ ¬b ↔ y>25 ∧ s) ∧ (b → a) := by
  unfold silence at *
  grind

theorem transition (y : Nat) (s a b c d : Prop) (h : silence «rabbi-ila-jerusalem» y s a b) (k : silence «rabbi-ila-jerusalem» (y+1) s c d) : (¬b ∧ d ↔ y=25 ∧ ¬s) := by
  unfold silence at *
  grind

end Talmud.WidowSilentYears
