import VerifiedTalmud.Catalog

namespace Talmud.AdarAnnouncement
open Catalog
set_option autoImplicit false

def late (p : Person) (d s : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (0<s ∧ d+s=60)

theorem lead (d s : Nat) (x : late «rabbi-yehoshua-b-levi» d s) : d<60 ∧ 60-d=s ∧ (d≤30 ↔ 30≤s) := by
  unfold late at *
  grind

theorem adjust (d s k t : Nat) (x : late «rabbi-yehoshua-b-levi» d s) (y : late «rabbi-yehoshua-b-levi» k t) : (s<t ↔ k<d) ∧ d-k=t-s := by
  unfold late at *
  grind

end Talmud.AdarAnnouncement
