import VerifiedTalmud.Catalog

namespace Talmud.TirionCalendar
open Catalog
set_option autoImplicit false

def choice (p : Person) (d : Nat) (t : Prop) := p=«rabbi-yose-b-chalafta» ∧ d=11 ∨ p=«rabbi-meir» ∧ d=12 ∧ ¬t

theorem adjacent (a b : Nat) (t : Prop) (h : choice «rabbi-yose-b-chalafta» a t) (k : choice «rabbi-meir» b t) : b=a+1 ∧ ¬t := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold choice at *
  grind

theorem survive (d : Nat) (h : choice «rabbi-meir» d False) : ¬choice «rabbi-meir» d True ∧ choice «rabbi-yose-b-chalafta» (d-1) True := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold choice at *
  grind

end Talmud.TirionCalendar
