import VerifiedTalmud.Catalog

namespace Talmud.SivanWeekday
open Catalog
set_option autoImplicit false

def calendar (p : Person) (a b : Nat) := p=«rabbi-yose-b-chalafta» ∧ (29≤a ∧ a≤30 ∧ 29≤b ∧ b≤30 ∧ (5+a+b) % 7=0)

theorem sunday (a b : Nat) : calendar «rabbi-yose-b-chalafta» a b ↔ a=29 ∧ b=29 := by
  unfold calendar at *
  grind

theorem challenge (a b : Nat) (x : 29≤a) (y : a≤30) (h : (5+a) % 7=0) (k : calendar «rabbi-yose-b-chalafta» a b) : False := by
  unfold calendar at *
  grind

end Talmud.SivanWeekday
