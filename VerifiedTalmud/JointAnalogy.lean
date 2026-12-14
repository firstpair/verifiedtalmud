import VerifiedTalmud.Catalog

namespace Talmud.JointAnalogy
open Catalog

/- SOURCE: Bava Kamma 88a:11–13.
MODELING: Track only the two specific defeaters to the analogy. A pair avoids both common defects if one is a man and one is not disqualified through his acts. -/

def pair (man : Prop) (acts : Prop) (otherMan : Prop) (otherActs : Prop) := (man ∨ otherMan) ∧ ¬(acts ∧ otherActs)

theorem partnerSelection (man : Prop) (acts : Prop) (otherMan : Prop) (otherActs : Prop) : man → acts → (pair man acts otherMan otherActs ↔ ¬otherActs) := by
  unfold pair at *
  grind

theorem whenBothAloneFail (man : Prop) (acts : Prop) (otherMan : Prop) (otherActs : Prop) : pair man acts otherMan otherActs → (man → acts) → (otherMan → otherActs) → ¬(man ↔ otherMan) ∧ ¬(acts ↔ otherActs) := by
  unfold pair at *
  grind

end Talmud.JointAnalogy
