import VerifiedTalmud.Catalog

namespace Talmud.RedundantDefect
open Catalog

/- SOURCE: Chullin 48b:6.
MODELING: Model the objection to Isaac Nappaha's proposed acceptance. If missing means external, it duplicates the first category. If internal, it excludes this specimen. -/

def proposal (p : Person) (accepted : Prop) := p=«rabbi-yitzhak-nappaha» ∧ accepted

def objection (external : Prop) (distinct : Prop) (accepted : Prop) := (external → ¬distinct) ∧ (¬external → ¬accepted)

theorem nonredundancy (external : Prop) (distinct : Prop) (accepted : Prop) : objection external distinct accepted → distinct → ¬proposal «rabbi-yitzhak-nappaha» accepted := by
  unfold proposal objection at *
  grind

theorem whatAcceptanceCosts (external : Prop) (distinct : Prop) (accepted : Prop) : proposal «rabbi-yitzhak-nappaha» accepted → (objection external distinct accepted ↔ external ∧ ¬distinct) := by
  unfold proposal objection at *
  grind

end Talmud.RedundantDefect
