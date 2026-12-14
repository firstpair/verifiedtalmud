import VerifiedTalmud.Catalog

namespace Talmud.StudyAndReconciliation
open Catalog
set_option autoImplicit false

def course (p : Person) (e r l : Nat) := p=«rabbi-chiyya-b-abba» ∧ (e≤r ∧ r≤l)

theorem delay (e r l : Nat) (x : course «rabbi-chiyya-b-abba» e r l) : e≤l ∧ r-e≤l-e := by
  unfold course at *
  grind

theorem unfinished (e r l : Nat) (h : l<r) : ¬course «rabbi-chiyya-b-abba» e r l ∧ ¬course «rabbi-chiyya-b-abba» l r l := by
  unfold course at *
  grind

end Talmud.StudyAndReconciliation
