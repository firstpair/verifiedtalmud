import VerifiedTalmud.Catalog

namespace Talmud.MaamarAfterBill
open Catalog

/- SOURCE: Yevamot 52b:5.
MODELING: Formalize the objection to attributing the first clause to Akiva. A required second bill is treated as evidence that the intervening act had effect. -/

def akiva (p : Person) (bill : Prop) (effective : Prop) := p=Person.akiva ∧ (bill → ¬effective)

def evidence (effective : Prop) (secondBill : Prop) := secondBill → effective

theorem incompatibleAttribution (bill : Prop) (effective : Prop) (secondBill : Prop) : akiva Person.akiva bill effective → evidence effective secondBill → bill → ¬secondBill := by
  unfold akiva evidence at *
  grind

theorem weakeningTheInference (bill : Prop) (effective : Prop) (secondBill : Prop) : akiva Person.akiva bill effective → bill → secondBill → ¬effective ∧ ¬evidence effective secondBill := by
  unfold akiva evidence at *
  grind

end Talmud.MaamarAfterBill
