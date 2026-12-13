import VerifiedTalmud.Catalog

namespace Talmud.InvitationObjection
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 7:3:2.
MODELING: Jacob bar Aha defends either attested wording in the four-person case. Compare the stricter preference for the imperative with his noncriticism rule, assuming one formula was used. -/

def reply (p : Person) (inclusive : Prop) (imperative : Prop) (criticized : Prop) := p=«rabbi-yaakov-b-acha» ∧ (inclusive ∨ imperative → ¬criticized)

def strict (imperative : Prop) (criticized : Prop) := criticized ↔ ¬imperative

def exclusive (inclusive : Prop) (imperative : Prop) := ¬(inclusive ↔ imperative)

theorem identifyingTheObjectedWording (inclusive : Prop) (imperative : Prop) (criticized : Prop) : exclusive inclusive imperative → strict imperative criticized → criticized → inclusive ∧ ¬reply «rabbi-yaakov-b-acha» inclusive imperative criticized := by
  unfold reply strict exclusive at *
  grind

theorem commonGround (inclusive : Prop) (imperative : Prop) (criticized : Prop) : exclusive inclusive imperative → (reply «rabbi-yaakov-b-acha» inclusive imperative criticized ∧ strict imperative criticized ↔ imperative ∧ ¬criticized) := by
  unfold reply strict exclusive at *
  grind

end Talmud.InvitationObjection
