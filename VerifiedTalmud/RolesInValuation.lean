import VerifiedTalmud.Catalog

namespace Talmud.RolesInValuation
open Catalog

/- SOURCE: Arakhin 5b:8–15.
MODELING: Restrict to the disputed case of a gentile. Each reading allocates one inclusion and one exclusion between maker and subject. The descriptive predicates do not endorse the analogies. -/

def meir (p : Person) (vows : Prop) (valued : Prop) := p=«rabbi-meir» ∧ valued ∧ ¬vows

def judah (p : Person) (vows : Prop) (valued : Prop) := p=«rabbi-yehudah-b-ilai» ∧ vows ∧ ¬valued

theorem coverageOfInterpretations (vows : Prop) (valued : Prop) : (meir «rabbi-meir» vows valued ∨ judah «rabbi-yehudah-b-ilai» vows valued) ↔ ¬(vows ↔ valued) := by
  unfold meir judah at *
  grind

theorem roleReversal (vows : Prop) (valued : Prop) : (meir «rabbi-meir» vows valued ↔ judah «rabbi-yehudah-b-ilai» valued vows) ∧ ¬(meir «rabbi-meir» vows valued ∧ judah «rabbi-yehudah-b-ilai» vows valued) := by
  unfold meir judah at *
  grind

end Talmud.RolesInValuation
