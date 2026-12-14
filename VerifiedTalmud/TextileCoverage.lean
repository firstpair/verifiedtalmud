import VerifiedTalmud.Catalog

namespace Talmud.TextileCoverage
open Catalog

/- SOURCE: Shabbat 27a:7.
MODELING: Compare the school’s quoted extension with a baseline restricted to wool or linen. Additional denotes one of the listed other fibers. Attribute recognition of divergent formulations to Abaye. -/

def broad (p : Person) (wool : Prop) (linen : Prop) (additional : Prop) := p=abaye ∧ (wool ∨ linen ∨ additional)

def base (wool : Prop) (linen : Prop) := wool ∨ linen

theorem decisiveExample (wool : Prop) (linen : Prop) (additional : Prop) : broad abaye wool linen additional ∧ ¬base wool linen ↔ additional ∧ ¬wool ∧ ¬linen := by
  unfold broad base at *
  grind

theorem insufficientExclusion (wool : Prop) (linen : Prop) (additional : Prop) : ¬wool → linen → (base wool linen ∧ broad abaye wool linen additional) ∧ broad abaye False True False := by
  unfold broad base at *
  grind

end Talmud.TextileCoverage
