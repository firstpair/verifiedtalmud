import VerifiedTalmud.Catalog

namespace Talmud.SingleSanction
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:1:6.
MODELING: Nathan bar Hoshiah favors payment in the overlap case. Separate his priority argument from the one-sanction limit. -/

def limit (monetary : Prop) (other : Prop) (competing : Prop) := competing → ¬(monetary ∧ other)

def priorityRule (p : Person) (monetary : Prop) (competing : Prop) := p=«rebbi-nathan-b-hoshaiah» ∧ (competing → monetary)

theorem combiningGrounds (monetary : Prop) (other : Prop) (competing : Prop) : competing → limit monetary other competing → priorityRule «rebbi-nathan-b-hoshaiah» monetary competing → monetary ∧ ¬other := by
  unfold limit priorityRule at *
  grind

theorem underdeterminedByLimit (competing : Prop) : competing → limit True False competing ∧ limit False True competing ∧ ¬priorityRule «rebbi-nathan-b-hoshaiah» False competing := by
  unfold limit priorityRule at *
  grind

end Talmud.SingleSanction
