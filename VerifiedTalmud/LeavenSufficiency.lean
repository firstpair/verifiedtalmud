import VerifiedTalmud.Catalog

namespace Talmud.LeavenSufficiency
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 2:8:2.
MODELING: For the combined-only case assume additive activity on one scale. Compare the anonymous lay restriction with Simeon's permission, excluding the case in which both suffice alone. -/

def permission (p : Person) (heave : Nat) (seventh : Nat) (needed : Nat) (lay : Prop) := p=«shimon-bar-yochai» ∧ ((heave<needed ∧ seventh<needed ∧ needed≤heave+seventh) → lay)

def initial (heave : Nat) (seventh : Nat) (needed : Nat) (lay : Prop) := (heave<needed ∧ seventh<needed ∧ needed≤heave+seventh) → ¬lay

theorem genuineCooperation (heave : Nat) (seventh : Nat) (needed : Nat) (lay : Prop) : ¬(permission «shimon-bar-yochai» heave seventh needed lay ∧ initial heave seventh needed lay) → 0<heave ∧ 0<seventh ∧ 2≤needed := by
  unfold permission initial at *
  grind

theorem minimumSecondContribution (heave : Nat) (seventh : Nat) (needed : Nat) (lay : Prop) : 0<heave → heave<needed → (permission «shimon-bar-yochai» heave (needed-heave) needed lay ↔ lay) ∧ (seventh<needed-heave → permission «shimon-bar-yochai» heave seventh needed False ∧ initial heave seventh needed False) := by
  unfold permission initial at *
  grind

end Talmud.LeavenSufficiency
