import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 59a:1. Yehoshua values buds as ready for harvest. The Sages compare the vineyard before and after.
MODEL: Use whole monetary units and a nonincreasing vineyard value. Compare only the budding case.
-/
namespace Talmud.BuddingGrapeAward
open Catalog

def test (v : Person) (sages : Prop) (ripe before after paid : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ after≤before ∧ (sages ∧ after+paid=before ∨ ¬sages ∧ paid=ripe)

theorem criterion (r b a : Nat) (_h : a≤b) :
    (∀ p, test «rabbi-yehoshua-b-hananyah» True r b a p ↔ test «rabbi-yehoshua-b-hananyah» False r b a p) ↔ a+r=b := by
  constructor
  · intro h
    have := h r
    simp [test] at * <;> omega
  · intro h p
    simp [test] <;> omega

theorem boundary (r b a x y : Nat) (_h : test «rabbi-yehoshua-b-hananyah» True r b a x) (_j : test «rabbi-yehoshua-b-hananyah» False r b a y) :
    x<y ↔ b<a+r := by
  simp [test] at * <;> grind

end Talmud.BuddingGrapeAward
