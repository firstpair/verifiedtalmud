import VerifiedTalmud.Catalog

namespace Talmud.IntactCheck
open Catalog
set_option autoImplicit false

def inspection (p : Person) (w m j : Prop) := p=«rav-nahman-b-yitzhak» ∧ ((w → m ∨ j) ∧ (j → w))

theorem necessary (w m j : Prop) (x : inspection «rav-nahman-b-yitzhak» w m j) (h : w) (q : ¬j) : m ∧ ¬(m ↔ j) := by
  unfold inspection at *
  grind

theorem countermodel (j : Prop) : (inspection «rav-nahman-b-yitzhak» True True j ∧ inspection «rav-nahman-b-yitzhak» True False j) ↔ j := by
  unfold inspection at *
  grind

end Talmud.IntactCheck
