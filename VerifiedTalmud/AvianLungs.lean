import VerifiedTalmud.Catalog

namespace Talmud.AvianLungs
open Catalog
set_option autoImplicit false

def readings (p : Person) (v t i : Prop) := p=«hizkiyah-b-hiyya» ∧ (¬v ∨ ¬t ∨ ¬i)

theorem narrow (v t i : Prop) (a : readings «hizkiyah-b-hiyya» v t i) (b : v) (c : t) : ¬i := by
  unfold readings at *
  grind

theorem residual (v i : Prop) (a : v) (b : i) : (readings «hizkiyah-b-hiyya» v True i ∨ readings «hizkiyah-b-hiyya» v False i) ∧ ¬readings «hizkiyah-b-hiyya» v True i := by
  unfold readings at *
  grind

end Talmud.AvianLungs
