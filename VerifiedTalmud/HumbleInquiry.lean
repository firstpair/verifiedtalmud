import VerifiedTalmud.Catalog

namespace Talmud.HumbleInquiry
open Catalog
set_option autoImplicit false

def study (p : Person) (q s e a : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ ((q → e) ∧ (s → ¬a))

theorem diagnosis (q s : Prop) (h : study «rabbi-shmuel-b-nahmani» q s False True) : ¬q ∧ ¬s := by
  unfold study at *
  grind

theorem converse : study «rabbi-shmuel-b-nahmani» False False True False ∧ ¬ study «rabbi-shmuel-b-nahmani» False True False True := by
  unfold study at *
  grind

end Talmud.HumbleInquiry
