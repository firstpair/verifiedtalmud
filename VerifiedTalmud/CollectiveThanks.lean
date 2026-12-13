import VerifiedTalmud.Catalog

namespace Talmud.CollectiveThanks
open Catalog

/- SOURCE: Berakhot 54b:19–20.
MODELING: Apply Abaye's quorum requirement with Rav Yehuda responding to the visitors' blessing. Count those present as in the answer, without deciding who counts toward ten. -/

def discharge (p : Person) (present : Nat) (others : Prop) (amen : Prop) := p=abaye ∧ present≥10 ∧ others ∧ amen

theorem quorumBoundary (present : Nat) (others : Prop) (amen : Prop) : ¬discharge abaye present others amen ∧ discharge abaye (present+1) others amen ↔ present=9 ∧ others ∧ amen := by
  unfold discharge at *
  grind

theorem verbalFailure (present : Nat) (extra : Nat) (others amen : Prop) : present≥10 → ¬discharge abaye present others amen → (¬others ∨ ¬amen) ∧ ¬discharge abaye (present+extra) others amen := by
  unfold discharge at *
  grind

end Talmud.CollectiveThanks
