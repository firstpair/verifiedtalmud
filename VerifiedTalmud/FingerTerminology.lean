import VerifiedTalmud.Catalog

namespace Talmud.FingerTerminology
open Catalog

/- SOURCE: Menachot 10a:17–18.
MODELING: Compare the proposed pairing of priesthood with finger terminology against Shimon’s independent hand and finger rules. Keep the separate hand rule fixed in both tests. -/

def fingerTerminology (p : Person) (hand : Prop) (finger : Prop) (priest : Prop) := p=«shimon-bar-yochai» ∧ ((hand ∨ finger) ∧ ¬(hand ∨ (priest ∧ finger)))

theorem criterion (hand : Prop) (finger : Prop) (priest : Prop) : fingerTerminology «shimon-bar-yochai» hand finger priest ↔ finger ∧ ¬priest ∧ ¬hand := by
  unfold fingerTerminology at *
  grind

theorem consequence (hand : Prop) (finger : Prop) : ¬fingerTerminology «shimon-bar-yochai» hand finger True ∧ (fingerTerminology «shimon-bar-yochai» hand finger False ↔ finger ∧ ¬hand) := by
  unfold fingerTerminology at *
  grind

end Talmud.FingerTerminology
