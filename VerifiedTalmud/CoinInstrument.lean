import VerifiedTalmud.Catalog

namespace Talmud.CoinInstrument
open Catalog
set_option autoImplicit false

def consistent (p : Person) (c e : Prop) := (p=«ulla» ∨ p=«rabbi-yochanan-b-napacha») ∧ (c → ¬e)

theorem limit (c e : Prop) : consistent «ulla» c e ∧ consistent «rabbi-yochanan-b-napacha» c (¬e) ↔ ¬c := by
  have distinct : «ulla» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold consistent at *
  grind

theorem infer (c e : Prop) (x : consistent «rabbi-yochanan-b-napacha» c e) (h : e) : ¬c ∧ ¬consistent «ulla» (¬c) e := by
  have distinct : «ulla» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold consistent at *
  grind

end Talmud.CoinInstrument
