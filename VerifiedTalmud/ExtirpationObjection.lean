import VerifiedTalmud.Catalog

namespace Talmud.ExtirpationObjection
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 2:7:4.
MODELING: Use the Anointed counterexample to test universalizing the rationale Johanan gives for Eliezer. Contrast an implication limited to the Temple impurity dispute. -/

def localRule (p : Person) (severe : Prop) (male : Prop) (temple : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (temple ∧ severe → male)

def globalRule (severe : Prop) (male : Prop) := severe → male

theorem scopeDistinction (severe : Prop) (male : Prop) (temple : Prop) : severe → ¬male → (localRule «rabbi-yochanan-b-napacha» severe male temple ↔ ¬temple) := by
  unfold localRule at *
  grind

theorem fullSeparation (severe : Prop) (male : Prop) (temple : Prop) : localRule «rabbi-yochanan-b-napacha» severe male temple ∧ ¬globalRule severe male ↔ severe ∧ ¬temple ∧ ¬male := by
  unfold localRule globalRule at *
  grind

end Talmud.ExtirpationObjection
