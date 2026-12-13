import VerifiedTalmud.Catalog

namespace Talmud.FeastQualifications
open Catalog

/- SOURCE: Pesachim 49a:11–14.
MODELING: Consider the two wedding examples with a nonpriest groom, distinguishing a scholar from an unlearned groom under the final reconciliation. Encode examples only as exclusions. Rabbi Shimon's rule supplies a necessary condition for a scholar's participation. No prediction of economic outcomes. -/

def examples (p : Person) (priestFamily : Prop) (scholarFamily : Prop) (learned : Prop) (mitzvah : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((( priestFamily ∨ scholarFamily) ∧ ¬learned) → ¬mitzvah)

def rule (p : Person) (mitzvah : Prop) (benefits : Prop) := p=«shimon-bar-yochai» ∧ (benefits → mitzvah)

theorem combinedConstraint (priestFamily : Prop) (scholarFamily : Prop) (learned : Prop) (mitzvah : Prop) (benefits : Prop) : examples «rabbi-yochanan-b-napacha» priestFamily scholarFamily learned mitzvah → rule «shimon-bar-yochai» mitzvah benefits → priestFamily ∨ scholarFamily → benefits → learned ∧ mitzvah := by
  unfold examples rule at *
  grind

theorem noBlanketPermission (priestFamily : Prop) (scholarFamily : Prop) (learned : Prop) (mitzvah : Prop) (benefits : Prop) : learned → benefits → (examples «rabbi-yochanan-b-napacha» priestFamily scholarFamily learned mitzvah ∧ rule «shimon-bar-yochai» mitzvah benefits ↔ mitzvah) := by
  unfold examples rule at *
  grind

end Talmud.FeastQualifications
