import VerifiedTalmud.Catalog

namespace Talmud.RedundantCategory
open Catalog

/- SOURCE: Sanhedrin 76a:26.
MODELING: Formalize only the objection to the two-part enumeration reported for Akiva. Treat the question of subsumption conditionally. -/

def enumeration (p : Person) (delayed : Prop) (crafty : Prop) (listed : Prop) := p=Person.akiva ∧ (listed ↔ crafty ∨ delayed)

def overlap (delayed : Prop) (crafty : Prop) := delayed → crafty

theorem redundancyCriterion (delayed : Prop) (crafty : Prop) (listed : Prop) : enumeration Person.akiva delayed crafty listed → ((listed ↔ crafty) ↔ overlap delayed crafty) := by
  unfold enumeration overlap at *
  grind

theorem independentContribution (delayed : Prop) (crafty : Prop) (listed : Prop) : enumeration Person.akiva delayed crafty listed → listed → ¬crafty → delayed ∧ ¬overlap delayed crafty := by
  unfold enumeration overlap at *
  grind

end Talmud.RedundantCategory
