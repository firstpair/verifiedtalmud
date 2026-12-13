import VerifiedTalmud.Catalog

namespace Talmud.LiquidPreferred
open Catalog
set_option autoImplicit false

def liquid (p : Person) (f o v : Prop) := p=«rabbi-yirmeyah» ∧ (v ↔ o) ∨ p=«rabbi-yehudah-b-pazi» ∧ (v ↔ o ∧ ¬f)

theorem gap (f o : Prop) : (liquid «rabbi-yirmeyah» f o True ∧ liquid «rabbi-yehudah-b-pazi» f o False) ↔ f ∧ o := by
  have distinct : «rabbi-yirmeyah» ≠ «rabbi-yehudah-b-pazi» := by decide
  unfold liquid at *
  grind

theorem infer (f o v : Prop) (x : liquid «rabbi-yehudah-b-pazi» f o v) (h : v) : liquid «rabbi-yirmeyah» f o v ∧ ¬f := by
  have distinct : «rabbi-yirmeyah» ≠ «rabbi-yehudah-b-pazi» := by decide
  unfold liquid at *
  grind

end Talmud.LiquidPreferred
