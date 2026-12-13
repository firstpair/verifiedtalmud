import VerifiedTalmud.Catalog

namespace Talmud.SurplusDinar
open Catalog

/- SOURCE: Ketubot 90b:17–20.
MODELING: Shimon requires a dinar surplus above both maternal settlements. Work in integral dinars. Test the stated condition without endorsing the attempted identification of the underlying dispute. -/

def surplus (p : Person) (estate : Nat) (first : Nat) (second : Nat) := p=«shimon-bar-yochai» ∧ (first+second+1≤estate)

theorem criterion (estate : Nat) (first : Nat) (second : Nat) : ¬surplus «shimon-bar-yochai» estate first second ∧ surplus «shimon-bar-yochai» (estate+1) first second ↔ estate=first+second := by
  unfold surplus at *
  grind

theorem consequence (estate : Nat) (first : Nat) (second : Nat) (n : Nat) : surplus «shimon-bar-yochai» estate (first+n) second ↔ surplus «shimon-bar-yochai» estate first (second+n) := by
  unfold surplus at *
  grind

end Talmud.SurplusDinar
