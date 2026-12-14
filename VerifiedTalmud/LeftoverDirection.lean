import VerifiedTalmud.Catalog

namespace Talmud.LeftoverDirection
open Catalog
set_option autoImplicit false

def inference (p : Person) (a b x y : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((a ∧ ¬b → y → x) ∧ ¬x)

theorem transfer (a b x y : Prop) (h : inference «rabbi-eliezer-b-hyrcanus» a b x y) (k : a) (l : ¬b) : ¬y := by
  unfold inference at *
  grind

theorem challenge (a b x y : Prop) (h : inference «rabbi-eliezer-b-hyrcanus» a b x y) (k : y) : ¬a ∨ b := by
  unfold inference at *
  grind

end Talmud.LeftoverDirection
