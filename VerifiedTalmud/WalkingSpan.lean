import VerifiedTalmud.Catalog

namespace Talmud.WalkingSpan
open Catalog

/- SOURCE: Eruvin 48a:10–12.
MODELING: Use integral cubits across one axis of Meir’s square. Compare walking between points with carrying over the same span under Rava’s distinction. The eight applies to walking. -/

def walk (p : Person) (distance : Nat) := p=«rabbi-meir» ∧ distance≤8

def carry (p : Person) (distance : Nat) := p=rava ∧ distance≤4

theorem additionalDistances (distance : Nat) : walk «rabbi-meir» distance ∧ ¬carry rava distance ↔ 5≤distance ∧ distance≤8 := by
  unfold walk carry at *
  grind

theorem oppositePoints (distance : Nat) : distance≤4 → walk «rabbi-meir» (distance+distance) ∧ (carry rava (distance+distance) ↔ distance≤2) := by
  unfold walk carry at *
  grind

end Talmud.WalkingSpan
