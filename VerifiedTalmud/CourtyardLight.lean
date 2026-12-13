import VerifiedTalmud.Catalog

namespace Talmud.CourtyardLight
open Catalog

/- SOURCE: Pesachim 8a:2–3.
MODELING: Combine Rava’s courtyard exemption and portico lighting case with the contrast to side areas away from an opening. Assume search otherwise required. -/

def courtyardLight (p : Person) (court : Prop) (direct : Prop) := p=rava ∧ (¬court ∧ ¬direct)

theorem criterion (court : Prop) : courtyardLight rava court False ∧ ¬courtyardLight rava court True ↔ ¬court := by
  unfold courtyardLight at *
  grind

theorem consequence (court : Prop) (direct : Prop) (other : Prop) : (¬courtyardLight rava court direct ∧ ¬courtyardLight rava court other) ↔ court ∨ direct ∧ other := by
  unfold courtyardLight at *
  grind

end Talmud.CourtyardLight
