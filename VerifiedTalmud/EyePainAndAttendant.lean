import VerifiedTalmud.Catalog

namespace Talmud.EyePainAndAttendant
open Catalog
set_option autoImplicit false

def covered (p : Person) (e c a : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (e ∧ (c ∨ a))

theorem pair (e : Prop) (x : covered «rabban-shimon-b-gamliel-(ii)» e True False) : covered «rabban-shimon-b-gamliel-(ii)» e False True ∧ ¬covered «rabban-shimon-b-gamliel-(ii)» e False False := by
  unfold covered at *
  grind

theorem test (e c a : Prop) (h : covered «rabban-shimon-b-gamliel-(ii)» e c a) (k : ¬c) : a ∧ covered «rabban-shimon-b-gamliel-(ii)» e True False := by
  unfold covered at *
  grind

end Talmud.EyePainAndAttendant
