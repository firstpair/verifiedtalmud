import VerifiedTalmud.Catalog

namespace Talmud.MuddyFeet
open Catalog
set_option autoImplicit false

def exception (p : Person) (f m e : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (f ∧ m ∧ e)

theorem whichReading (m e : Prop) : (¬ exception «rabban-shimon-b-gamliel-(ii)» True m e ∧ (m ∨ e)) ↔ (m ↔ ¬e) := by
  unfold exception at *
  grind

theorem pooling (m e c d : Prop) : (exception «rabban-shimon-b-gamliel-(ii)» True (m ∨ c) (e ∨ d) ∧ ¬ exception «rabban-shimon-b-gamliel-(ii)» True m e ∧ ¬ exception «rabban-shimon-b-gamliel-(ii)» True c d) ↔ (m ∧ ¬e ∧ ¬c ∧ d) ∨ (¬m ∧ e ∧ c ∧ ¬d) := by
  unfold exception at *
  grind

end Talmud.MuddyFeet
