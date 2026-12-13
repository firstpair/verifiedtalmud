import VerifiedTalmud.Catalog

namespace Talmud.ZibaLineage
open Catalog

/- SOURCE: Yevamot 62a:14.
MODELING: Rav's denial of legal descent is challenged with Ziba's household count. Ordinary denotes descriptive kinship. Test whether descriptive kinship entails legal lineage. -/

def account (p : Person) (sons : Nat) (servants : Nat) (legal : Prop) (ordinary : Prop) := p=rav ∧ sons=15 ∧ servants=20 ∧ ¬legal ∧ (0<sons → ordinary)

def bridge (legal : Prop) (ordinary : Prop) := ordinary → legal

theorem descriptiveCounterexample (sons : Nat) (servants : Nat) (legal : Prop) (ordinary : Prop) : account rav sons servants legal ordinary → ordinary ∧ ¬bridge legal ordinary := by
  unfold account bridge at *
  grind

theorem separateCounts (sons : Nat) (servants : Nat) (legal : Prop) (ordinary : Prop) : account rav sons servants legal ordinary → sons+servants=35 ∧ servants=sons+5 ∧ ¬legal := by
  unfold account at *
  grind

end Talmud.ZibaLineage
