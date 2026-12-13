import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfGift
open Catalog

/- SOURCE: Nedarim 38a:4–6.
MODELING: Model Rabbi Yose ben Hanina's initial exclusivity claim and the Gemara's narrowing to analytical reasoning. Mandated denotes obligatory transmission to Israel, assumed incompatible with an exclusively voluntary extension for the same object. -/

def initial (p : Person) (exclusive : Prop) := p=«rabbi-yose-b-chanina» ∧ exclusive

def narrowed (analysis : Prop) (exclusive : Prop) := analysis → exclusive

def command (exclusive : Prop) (mandated : Prop) := mandated → ¬exclusive

theorem forceOfObjection (analysis : Prop) (exclusive : Prop) (mandated : Prop) : command exclusive mandated → mandated → ¬initial «rabbi-yose-b-chanina» exclusive ∧ (narrowed analysis exclusive ↔ ¬analysis) := by
  unfold initial narrowed command at *
  grind

theorem requiredScopeDistinction (analysis : Prop) (exclusive : Prop) (mandated : Prop) : command exclusive mandated → narrowed analysis exclusive → analysis → ¬mandated := by
  unfold narrowed command at *
  grind

end Talmud.ScopeOfGift
