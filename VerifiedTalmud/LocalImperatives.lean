import VerifiedTalmud.Catalog

namespace Talmud.LocalImperatives
open Catalog
set_option autoImplicit false

def status (p : Person) (a b c : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ¬a ∧ ¬b ∧ ¬c ∨ p=«rabbi-akiva» ∧ a ∧ b ∧ c

theorem contrast (a b c d e f : Prop) (x : status «rabbi-yishmael-b-elisha» a b c) (y : status «rabbi-akiva» d e f) : ¬(a ↔ d) ∧ ¬(b ↔ e) ∧ ¬(c ↔ f) := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold status at *
  grind

theorem countermodel (a b c d e f r : Prop) (x : status «rabbi-yishmael-b-elisha» a b c) (y : status «rabbi-akiva» d e f) : ¬((r ↔ a) ∧ (r ↔ d)) ∧ ((r ↔ a) ↔ ¬(r ↔ d)) := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold status at *
  grind

end Talmud.LocalImperatives
