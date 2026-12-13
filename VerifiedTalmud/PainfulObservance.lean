import VerifiedTalmud.Catalog

namespace Talmud.PainfulObservance
open Catalog
set_option autoImplicit false

def ground (p : Person) (q h : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (q ∨ h)

theorem exceptional (q h : Prop) : (ground «rabban-shimon-b-gamliel-(ii)» q h ∧ ¬ ground «rabban-shimon-b-gamliel-(ii)» q False) ↔ ¬q ∧ h := by
  unfold ground at *
  grind

theorem separate (a b h : Prop) : (ground «rabban-shimon-b-gamliel-(ii)» a h ∧ ¬ ground «rabban-shimon-b-gamliel-(ii)» b h) ↔ a ∧ ¬b ∧ ¬h := by
  unfold ground at *
  grind

end Talmud.PainfulObservance
