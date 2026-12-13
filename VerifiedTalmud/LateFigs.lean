import VerifiedTalmud.Catalog

namespace Talmud.LateFigs
open Catalog
set_option autoImplicit false

def comparison (p : Person) (t s h : Prop) := p=«rabbi-yehudah-b-pazi» ∧ (t ∧ ¬s ∧ (h → s))

theorem distinction (t s h : Prop) (x : comparison «rabbi-yehudah-b-pazi» t s h) : ¬(t → s) ∧ ¬h := by
  unfold comparison at *
  grind

theorem objection (t s : Prop) (x : comparison «rabbi-yehudah-b-pazi» t s False) : ¬comparison «rabbi-yehudah-b-pazi» t s True ∧ t≠s := by
  unfold comparison at *
  grind

end Talmud.LateFigs
