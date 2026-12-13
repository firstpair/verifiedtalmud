import VerifiedTalmud.Catalog

namespace Talmud.AlternativeJustifications
open Catalog

/- SOURCE: Niddah 13a:23–24.
MODELING: Restrict to the fear-based alternatives in the first paragraph and Rav Nahman's marriage ground in the second. Compare proposed explanations, without exhausting the following paragraph. -/

def fear (setting : Prop) (teacher : Prop) (reverence : Prop) := setting ∨ teacher ∨ reverence

def marriage (p : Person) (married : Prop) := p=«rav-nachman-b-yaakov» ∧ married

theorem onlyMarriage (setting : Prop) (teacher : Prop) (reverence : Prop) (married : Prop) : (fear setting teacher reverence ∨ marriage «rav-nachman-b-yaakov» married) ∧ ¬fear setting teacher reverence ↔ married ∧ ¬setting ∧ ¬teacher ∧ ¬reverence := by
  unfold fear marriage at *
  grind

theorem atLeastTwoRoutes (setting : Prop) (teacher : Prop) (reverence : Prop) (married : Prop) : ((fear setting teacher reverence ∨ marriage «rav-nachman-b-yaakov» False) ∧ (fear False False False ∨ marriage «rav-nachman-b-yaakov» married)) ↔ married ∧ fear setting teacher reverence := by
  unfold fear marriage at *
  grind

end Talmud.AlternativeJustifications
