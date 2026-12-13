import VerifiedTalmud.Catalog

namespace Talmud.JubileeSale
open Catalog

/- SOURCE: Arakhin 29b:5–7.
MODELING: Compare the two accounts of a sale in the Jubilee itself. An observation records whether sale ever took effect and whether the buyer retained title. Assume the field returns immediately under Rav. -/

def explains (p : Person) (effective : Prop) (retained : Prop) :=
 (p=rav ∧ (effective ∧ ¬retained)) ∨ (p=«shmuel-(amora)» ∧ (¬effective ∧ ¬retained))

theorem contrast (effective : Prop) (retained : Prop) : explains rav effective retained ∨ explains «shmuel-(amora)» effective retained ↔ ¬retained := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold explains; grind

theorem intersection (effective : Prop) (retained : Prop) : ¬(explains rav effective retained ∧ explains «shmuel-(amora)» effective retained) := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold explains; grind

end Talmud.JubileeSale
