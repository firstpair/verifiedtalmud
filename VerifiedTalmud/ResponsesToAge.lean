import VerifiedTalmud.Catalog

namespace Talmud.ResponsesToAge
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:5:17.
MODELING: Test the two homilies as norms with independent triggers. Familiarity concerns Torah and aging concerns the community. -/

def yose (p : Person) (stale : Prop) (despise : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (stale → ¬despise)

def zeira (p : Person) (aged : Prop) (repair : Prop) := p=«rav-zera» ∧ (aged → repair)

theorem twoDuties (stale : Prop) (aged : Prop) (despise : Prop) (repair : Prop) : stale → aged → (yose «rebbi-yose-b-rebbu-abun» stale despise ∧ ¬zeira «rav-zera» aged repair ↔ ¬despise ∧ ¬repair) := by
  unfold yose zeira at *
  grind

theorem whichTrigger (stale : Prop) (aged : Prop) (despise : Prop) (repair : Prop) : despise → ¬repair → (yose «rebbi-yose-b-rebbu-abun» stale despise ∧ zeira «rav-zera» aged repair ↔ ¬stale ∧ ¬aged) := by
  unfold yose zeira at *
  grind

end Talmud.ResponsesToAge
