import VerifiedTalmud.Catalog

namespace Talmud.NarratedTrial
open Catalog
set_option autoImplicit false

def observed (p : Person) (a b c : Prop) := p=«rabban-gamliel-b-rabbi-(iii)» ∧ ((a ↔ ¬b) ∧ (c ↔ a))

theorem unique (a b c : Prop) (x : observed «rabban-gamliel-b-rabbi-(iii)» a b c) : ¬(c ↔ b) ∧ ¬((c ↔ a) ∧ (c ↔ b)) := by
  unfold observed at *
  grind

theorem withoutComparison (a c : Prop) (x : c ↔ a) : observed «rabban-gamliel-b-rabbi-(iii)» a (¬a) c ∧ ¬ observed «rabban-gamliel-b-rabbi-(iii)» a a c := by
  unfold observed at *
  grind

end Talmud.NarratedTrial
