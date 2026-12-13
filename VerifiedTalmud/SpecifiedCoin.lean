import VerifiedTalmud.Catalog

namespace Talmud.SpecifiedCoin
open Catalog
set_option autoImplicit false

def concedes (p : Person) (a b : Prop) := p=«rabbi-yose-b-chalafta» ∧ b ∧ ¬(a ↔ b)

theorem reading (a b : Prop) (x : concedes «rabbi-yose-b-chalafta» a b) : ¬a ∧ ¬concedes «rabbi-yose-b-chalafta» b a := by
  unfold concedes at *
  grind

theorem weak (a b : Prop) (h : b) : (concedes «rabbi-yose-b-chalafta» a b ∨ concedes «rabbi-yose-b-chalafta» (¬a) b) ∧ ¬(concedes «rabbi-yose-b-chalafta» a b ∧ concedes «rabbi-yose-b-chalafta» (¬a) b) := by
  unfold concedes at *
  grind

end Talmud.SpecifiedCoin
