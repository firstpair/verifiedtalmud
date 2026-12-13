import VerifiedTalmud.Catalog

namespace Talmud.OrphanEstateGrades
open Catalog

/- SOURCE: Arakhin 22a:15–16.
MODELING: For the stated marriage-contract claim compare the objection assuming inferior land throughout with the appeal to Meir. Intermediate land is the alternative to inferior in this comparison. -/

def meir (p : Person) (orphan : Prop) (inferior : Prop) := p=«rabbi-meir» ∧ (inferior ↔ orphan)

def generic (inferior : Prop) := inferior

theorem relevanceOfEstate (orphan : Prop) (inferior : Prop) : generic inferior ∧ ¬meir «rabbi-meir» orphan inferior ↔ inferior ∧ ¬orphan := by
  unfold meir generic at *
  grind

theorem twoTransactions (a : Prop) (b : Prop) : meir «rabbi-meir» False a → meir «rabbi-meir» True b → ¬(a ↔ b) := by
  unfold meir at *
  grind

end Talmud.OrphanEstateGrades
