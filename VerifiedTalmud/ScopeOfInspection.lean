import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfInspection
open Catalog

/- SOURCE: Chullin 53b:10–11.
MODELING: Compare stated minimum coverage, without reading Samuel’s mention of one region as a denial of others. -/

def minimum (p : Person) (core : Prop) := p=«shmuel-(amora)» ∧ core

def extended (p : Person) (core : Prop) (rest : Prop) (signs : Prop) := p=rav ∧ core ∧ rest ∧ signs

theorem additionalScope (core : Prop) (rest : Prop) (signs : Prop) : minimum «shmuel-(amora)» core → (¬extended rav core rest signs ↔ ¬rest ∨ ¬signs) := by
  unfold minimum extended at *
  grind

theorem questionResolved (core : Prop) (rest : Prop) (signs : Prop) : minimum «shmuel-(amora)» core → rest → (extended rav core rest signs ↔ signs) := by
  unfold minimum extended at *
  grind

end Talmud.ScopeOfInspection
