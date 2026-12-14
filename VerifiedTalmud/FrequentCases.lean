import VerifiedTalmud.Catalog

namespace Talmud.FrequentCases
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:6:3.
MODELING: Use Mattaniah's description of the two reported overseas journeys as a binary customary classification for this argument only. -/

def policy (p : Person) (common : Prop) (restricted : Prop) := p=«rebbi-mattaniah» ∧ (restricted ↔ common)

def custom (common : Prop) (man : Prop) := common ↔ man

theorem recoveringTheDistinction (common : Prop) (restricted : Prop) (man : Prop) : policy «rebbi-mattaniah» common restricted → custom common man → (restricted ↔ man) := by
  unfold policy custom at *
  grind

theorem roleOfCustom (common : Prop) (restricted : Prop) : policy «rebbi-mattaniah» common restricted → common → ∀ b : Prop, policy «rebbi-mattaniah» True b → (restricted ↔ b) := by
  unfold policy at *
  grind

end Talmud.FrequentCases
