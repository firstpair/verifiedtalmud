import VerifiedTalmud.Catalog

namespace Talmud.CaravanIdentity
open Catalog
set_option autoImplicit false

def candidate (p : Person) (u c : Prop) := (p=«johanan-b-jonathan-the-lion-from-kefar-shihla» ∨ p=«jonathan-b-johanan-the-lion-from-kefar-shihla») ∧ (u → p=«johanan-b-jonathan-the-lion-from-kefar-shihla») ∧ (c → p≠«jonathan-b-johanan-the-lion-from-kefar-shihla»)

theorem crossCheck (u c : Prop) : (candidate «johanan-b-jonathan-the-lion-from-kefar-shihla» u c ∧ ¬candidate «jonathan-b-johanan-the-lion-from-kefar-shihla» u c) ↔ u ∨ c := by
  have diff : «johanan-b-jonathan-the-lion-from-kefar-shihla» ≠ «jonathan-b-johanan-the-lion-from-kefar-shihla» := by decide
  unfold candidate at *
  grind

theorem unique (a b : Person) (h : candidate a False True) (k : candidate b True False) : a=b := by
  unfold candidate at *
  grind

end Talmud.CaravanIdentity
