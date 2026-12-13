import VerifiedTalmud.Catalog

namespace Talmud.SwallowedMatza
open Catalog
set_option autoImplicit false

def outcome (p : Person) (w m b : Prop) := p=«rava» ∧ (m ↔ ¬w) ∧ ¬b

theorem separate (w m b : Prop) (x : outcome «rava» w m b) : (m ∧ ¬b ↔ ¬w) ∧ ¬(m ∧ b) := by
  unfold outcome at *
  grind

theorem change (w m b : Prop) (x : outcome «rava» w m b) : outcome «rava» (¬w) (¬m) b ∧ ¬outcome «rava» (¬w) m b := by
  unfold outcome at *
  grind

end Talmud.SwallowedMatza
