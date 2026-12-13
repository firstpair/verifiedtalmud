import VerifiedTalmud.Catalog

namespace Talmud.WaivedBenefit
open Catalog
set_option autoImplicit false

def waiver (p : Person) (w v b : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((w ∧ v → b))

theorem exception (w v b : Prop) (x : waiver «rabbi-eliezer-b-hyrcanus» w v b) : (w ∧ ¬b → ¬v) ∧ (v ∧ ¬b → ¬w) := by
  unfold waiver at *
  grind

theorem insufficient (w v : Prop) : (waiver «rabbi-eliezer-b-hyrcanus» w v False ↔ ¬w ∨ ¬v) ∧ waiver «rabbi-eliezer-b-hyrcanus» w v True := by
  unfold waiver at *
  grind

end Talmud.WaivedBenefit
