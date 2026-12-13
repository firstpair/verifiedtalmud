import VerifiedTalmud.Catalog

namespace Talmud.FinalIntent
open Catalog
set_option autoImplicit false

def challenged (p : Person) (knows later retracts : Prop) :=
  later ∧ retracts ∧ ¬(p = «rabbi-yehudah-b-ilai» ∧ knows)

theorem prevention (k l r : Prop) :
    (l ∧ r ∧ ¬challenged «rabbi-yehudah-b-ilai» k l r) ↔ k ∧ l ∧ r := by
  unfold challenged at *
  grind

theorem guarantee (k : Prop) :
    (∀ l r : Prop, ¬challenged «rabbi-yehudah-b-ilai» k l r) ↔ k := by
  constructor
  · intro h
    simpa [challenged] using h True True
  · intro h l r
    simp [challenged,h]

end Talmud.FinalIntent
