import VerifiedTalmud.Catalog

namespace Talmud.ValidButEnded
open Catalog

/- SOURCE: Yevamot 59b:10–11.
MODELING: Rav’s interpretation compared with the Gemara’s objection. Distinguish validity of formation from entitlement to continue, without supplying the reply on the next page. -/

def view (p : Person) (married : Prop) (divorce : Prop) := p=rav ∧ (married → divorce)

def textRule (married : Prop) (valid : Prop) := married → valid

def objection (valid : Prop) (divorce : Prop) := valid → ¬divorce

theorem validityInsufficient (married : Prop) (valid : Prop) (divorce : Prop) : view rav married divorce → textRule married valid → married → ¬objection valid divorce := by
  unfold view textRule objection at *
  grind

theorem hypotheticalDistinction  : view rav False False ∧ textRule False False ∧ objection False False := by
  unfold view textRule objection at *
  grind

end Talmud.ValidButEnded
