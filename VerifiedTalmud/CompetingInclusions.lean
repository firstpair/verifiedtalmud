import VerifiedTalmud.Catalog

namespace Talmud.CompetingInclusions
open Catalog

/- SOURCE: Niddah 32b:6–7.
MODELING: Judah invokes the doubled term while Ishmael son of Yohanan ben Beroka uses the explicit male designation. Compare textual support for including a minor independently of agreement on the result. -/

def competingInclusions (p : Person) (doubled : Prop) (maleTerm : Prop) :=
 (p=«rabbi-yehudah-b-ilai» ∧ (doubled)) ∨ (p=«rabbi-yishmael-b-yohanan-b-berokah» ∧ (maleTerm))

theorem contrast (doubled : Prop) (maleTerm : Prop) : competingInclusions «rabbi-yishmael-b-yohanan-b-berokah» doubled maleTerm ∧ ¬competingInclusions «rabbi-yehudah-b-ilai» doubled maleTerm ↔ maleTerm ∧ ¬doubled := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yishmael-b-yohanan-b-berokah» := by decide
  unfold competingInclusions; grind

theorem intersection (doubled : Prop) (maleTerm : Prop) : ¬(competingInclusions «rabbi-yehudah-b-ilai» doubled maleTerm ↔ competingInclusions «rabbi-yishmael-b-yohanan-b-berokah» doubled maleTerm) ↔ (doubled ∧ ¬maleTerm) ∨ (maleTerm ∧ ¬doubled) := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yishmael-b-yohanan-b-berokah» := by decide
  unfold competingInclusions; grind

end Talmud.CompetingInclusions
