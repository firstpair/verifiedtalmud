import VerifiedTalmud.Catalog

namespace Talmud.MitzvahMistake
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (h g l : Prop) := p=«rav-nachman-b-yaakov» ∧ ((h → l) ∧ (g → l))

theorem independent (h l : Prop) (x : h) (y : l) : exceptional «rav-nachman-b-yaakov» h True l ∧ exceptional «rav-nachman-b-yaakov» h False l := by
  unfold exceptional at *
  grind

theorem negative (h g l : Prop) (x : exceptional «rav-nachman-b-yaakov» h g l) (y : ¬l) : ¬g ∧ ¬h := by
  unfold exceptional at *
  grind

end Talmud.MitzvahMistake
