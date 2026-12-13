import VerifiedTalmud.Catalog

namespace Talmud.CourtyardBeams
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 1:3:4.
MODELING: Read Yose ben Abun's terse reply as proposing support by beams independently of a courtyard wall. Model physical feasibility only, without imposing any dimensions or rights. -/

def withBeams (p : Person) (wallCanSupport : Prop) (beamsCanSupport : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (wallCanSupport ∨ beamsCanSupport)

theorem rebuttingImpossibility (wallCanSupport : Prop) (beamsCanSupport : Prop) : ¬wallCanSupport ∧ withBeams «rebbi-yose-b-rebbu-abun» wallCanSupport beamsCanSupport ↔ ¬wallCanSupport ∧ beamsCanSupport := by
  unfold withBeams at *
  grind

theorem indeterminateWidthInference (beamsCanSupport : Prop) : beamsCanSupport → withBeams «rebbi-yose-b-rebbu-abun» True beamsCanSupport ∧ withBeams «rebbi-yose-b-rebbu-abun» False beamsCanSupport := by
  unfold withBeams at *
  grind

end Talmud.CourtyardBeams
