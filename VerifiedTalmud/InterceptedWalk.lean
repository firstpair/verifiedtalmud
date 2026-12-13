import VerifiedTalmud.Catalog

namespace Talmud.InterceptedWalk
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 4:9:1–2.
MODELING: Compare the two proposed arrangements for the destination direction with Judah’s allocation. In each reconstruction no eruv was made for the walker. -/

def judah (p : Person) (walker town : Prop) := p=«rabbi-yehudah-b-ilai» ∧ walker ∧ ¬town
def reading (made walker town : Prop) := (walker ↔ ¬made) ∧ (town ↔ made)

theorem matchesCase (m w t : Prop) (h : reading m w t) : judah «rabbi-yehudah-b-ilai» w t ↔ ¬m := by
  unfold judah reading at *
  grind

theorem oneFact (m w t : Prop) (h : reading m w t) : judah «rabbi-yehudah-b-ilai» w t ↔ w := by
  unfold judah reading at *
  grind

end Talmud.InterceptedWalk
