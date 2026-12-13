import VerifiedTalmud.Catalog

namespace Talmud.LeekLoads
open Catalog
set_option autoImplicit false

def permitted (p : Person) (b o s : Prop) := p=«rabbi-elazar-b-shimon» ∧ ((b ∧ s) ∨ (¬b ∧ o))

theorem diverge (b o s : Prop) : ¬(permitted «rabbi-elazar-b-shimon» b o s ↔ o) ↔ b ∧ ¬(o ↔ s) := by
  unfold permitted at *
  grind

theorem invariant (o s : Prop) : (permitted «rabbi-elazar-b-shimon» True o s ↔ permitted «rabbi-elazar-b-shimon» False o s) ↔ (o ↔ s) := by
  unfold permitted at *
  grind

end Talmud.LeekLoads
