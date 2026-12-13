import VerifiedTalmud.Catalog

namespace Talmud.HeatedLimbs
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 2:5:4.
MODELING: Reconstruct the attribution from the independent teaching by Samuel, assuming one restricted and one broader opinion. Broad means washing limb by limb, without inferring permission to wash the body at once. -/

def assignment (a b : Person) (broad : Person → Prop) :=
 (broad a ∧ ¬broad b) ∨ (broad b ∧ ¬broad a)

theorem infer (b : Person → Prop) (h : assignment rav «shmuel-(amora)» b) (k : ¬b «shmuel-(amora)») : b rav := by
  unfold assignment at *
  grind

theorem unique (b c : Person → Prop) (h : assignment rav «shmuel-(amora)» b) (k : assignment rav «shmuel-(amora)» c) : (b rav ↔ c rav) ↔ (b «shmuel-(amora)» ↔ c «shmuel-(amora)») := by
  unfold assignment at *
  grind

end Talmud.HeatedLimbs
