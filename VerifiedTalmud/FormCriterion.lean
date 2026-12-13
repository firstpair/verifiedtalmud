import VerifiedTalmud.Catalog

namespace Talmud.FormCriterion
open Catalog

/- SOURCE: Keritot 7b:8.
MODELING: Represent Meir's inclusion of the listed forms and the Sages' stated human-feature prerequisite. These are sufficient and necessary conditions respectively, not complete classifications. -/

def meir (p : Person) (listed : Prop) (required : Prop) := p=«rabbi-meir» ∧ (listed → required)

def sages (human : Prop) (required : Prop) := required → human

theorem combinedPremise (listed : Prop) (human : Prop) (required : Prop) : meir «rabbi-meir» listed required → sages human required → listed → human := by
  unfold meir sages at *
  grind

theorem testForcesChoice (listed : Prop) (human : Prop) (required : Prop) : listed → ¬human → (meir «rabbi-meir» listed required ↔ ¬sages human required) := by
  unfold meir sages at *
  grind

end Talmud.FormCriterion
