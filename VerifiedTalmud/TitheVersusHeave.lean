import VerifiedTalmud.Catalog

namespace Talmud.TitheVersusHeave
open Catalog
set_option autoImplicit false

def foods (p : Person) (t h g : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (t ∧ ¬h ∧ (g → t))

theorem separate (t h g : Prop) (x : foods «rabbi-yehoshua-b-levi» t h g) : ¬(t → h) ∧ ¬(¬h → ¬t) := by
  unfold foods at *
  grind

theorem distribution (t h : Prop) (x : foods «rabbi-yehoshua-b-levi» t h False) : foods «rabbi-yehoshua-b-levi» t h True ∧ ¬(t → False) := by
  unfold foods at *
  grind

end Talmud.TitheVersusHeave
