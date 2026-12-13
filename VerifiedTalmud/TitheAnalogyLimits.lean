import VerifiedTalmud.Catalog

namespace Talmud.TitheAnalogyLimits
open Catalog

/- SOURCE: Temurah 13a:7–9.
MODELING: Combine the Mishnah's animal test with the two restrictions Shimon derives by analogy to tithe. These are necessary filters only, not a claim of sufficiency. -/

def analogy (p : Person) (individual : Prop) (altar : Prop) := p=«shimon-bar-yochai» ∧ individual ∧ altar

def filters (individual : Prop) (altar : Prop) (animal : Prop) := animal ∧ individual ∧ altar

theorem residualExclusion (individual : Prop) (altar : Prop) (animal : Prop) : analogy «shimon-bar-yochai» individual altar ∧ ¬filters individual altar animal ↔ individual ∧ altar ∧ ¬animal := by
  unfold analogy filters at *
  grind

theorem twoIndependentExclusions (animal : Prop) : animal → ¬analogy «shimon-bar-yochai» True False ∧ ¬analogy «shimon-bar-yochai» False True ∧ filters True True True := by
  unfold analogy filters at *
  grind

end Talmud.TitheAnalogyLimits
