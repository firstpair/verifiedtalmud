import VerifiedTalmud.Catalog

namespace Talmud.ForgottenPractice
open Catalog
set_option autoImplicit false

def restored (p : Person) (e f r : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ (e<f ∧ f<r)

theorem interval (e f r : Nat) (h : restored «rebbi-yose-b-rebbu-abun» e f r) : 2≤r-e ∧ ¬restored «rebbi-yose-b-rebbu-abun» r f e := by
  unfold restored at *
  grind

theorem multiple (e f r : Nat) (h : restored «rebbi-yose-b-rebbu-abun» e f r) : (restored «rebbi-yose-b-rebbu-abun» e (f+1) r ∨ restored «rebbi-yose-b-rebbu-abun» e (f-1) r) ↔ e+2<r := by
  unfold restored at *
  grind

end Talmud.ForgottenPractice
