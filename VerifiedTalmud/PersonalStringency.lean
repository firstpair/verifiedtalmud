import VerifiedTalmud.Catalog

namespace Talmud.PersonalStringency
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:1:32–33.
MODELING: Represent Meir's stated permission for others and his own refusal in the disputed preparation case. Prior mixing satisfies the common requirement. This models the interpretive challenge alone. -/

def practice (p : Person) (prior : Prop) (selfCase : Prop) := p=«rabbi-meir» ∧ (prior ∨ ¬selfCase)

def common (prior : Prop) := prior

theorem detectingDisagreement (prior : Prop) (selfCase : Prop) : practice «rabbi-meir» prior selfCase ∧ ¬common prior ↔ ¬prior ∧ ¬selfCase := by
  unfold practice common at *
  grind

theorem valueOfAPersonalExample (prior : Prop) : (practice «rabbi-meir» prior True ↔ prior) ∧ (¬prior → practice «rabbi-meir» prior False) := by
  unfold practice at *
  grind

end Talmud.PersonalStringency
