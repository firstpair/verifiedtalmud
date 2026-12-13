import VerifiedTalmud.Catalog

namespace Talmud.BerryBalance
open Catalog
set_option autoImplicit false

def excess (p : Person) (leaves berries : Nat) (ripe : Prop) :=
  p = «rabbi-shimon-b-lakish» ∧ ripe ∧ leaves < berries

theorem repair (l b n : Nat) (h : excess «rabbi-shimon-b-lakish» l b True) :
    ¬excess «rabbi-shimon-b-lakish» l (b-n) True ↔ b-l ≤ n := by
  unfold excess at *
  grind

theorem contrast (l b : Nat) (r c : Prop) : (excess «rabbi-shimon-b-lakish» l b r ∧ ¬excess «rabbi-shimon-b-lakish» l b c) ↔ l < b ∧ r ∧ ¬c := by
  unfold excess at *
  grind

end Talmud.BerryBalance
