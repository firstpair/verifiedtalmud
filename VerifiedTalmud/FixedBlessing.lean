import VerifiedTalmud.Catalog

namespace Talmud.FixedBlessing
open Catalog
set_option autoImplicit false

def request (p : Person) (n f : Prop) := p=«rabbi-chiyya-b-abba» ∧ (n ∧ ¬f)

theorem liturgical (n : Prop) : ¬request «rabbi-chiyya-b-abba» n True ∧ (request «rabbi-chiyya-b-abba» n False ↔ n) := by
  unfold request at *
  grind

theorem distinguish (n f : Prop) (h : ¬request «rabbi-chiyya-b-abba» n f) (x : n) : f ∧ request «rabbi-chiyya-b-abba» n False := by
  unfold request at *
  grind

end Talmud.FixedBlessing
