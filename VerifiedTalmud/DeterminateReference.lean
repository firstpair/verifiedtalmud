import VerifiedTalmud.Catalog

namespace Talmud.DeterminateReference
open Catalog

/- SOURCE: Sanhedrin 79a:5–6.
MODELING: Limit the inquiry to the logical distinction between a class and a designated individual in Shimon's account. Test the additional necessary condition within an otherwise eligible class, without inferring a complete verdict. -/

def broad (eligible : Prop) := eligible

def narrow (p : Person) (designated : Prop) (coincides : Prop) (eligible : Prop) := p=«shimon-bar-yochai» ∧ eligible ∧ designated ∧ coincides

theorem twoFailedIdentifications (designated : Prop) (coincides : Prop) (eligible : Prop) : broad eligible ∧ ¬narrow «shimon-bar-yochai» designated coincides eligible ↔ eligible ∧ (¬designated ∨ ¬coincides) := by
  unfold broad narrow at *
  grind

theorem effectOfSpecificity (coincides : Prop) (eligible : Prop) : ¬(narrow «shimon-bar-yochai» True coincides eligible ↔ narrow «shimon-bar-yochai» False coincides eligible) ↔ eligible ∧ coincides := by
  unfold narrow at *
  grind

end Talmud.DeterminateReference
