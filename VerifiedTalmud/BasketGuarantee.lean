import VerifiedTalmud.Catalog
/-! 7:3:1. INFERENCE One basket is terumah, the other ordinary. Distinguish combined loss from the continuing disagreement over dough. -/
namespace Talmud.BasketGuarantee
open Catalog

inductive UseCase where | eaten | mixed | planted deriving DecidableEq
abbrev dough (view : Person) (u : UseCase) :=
  match u with
  | .eaten | .mixed | .planted => view = «rabbi-meir»

def possible (p : Person) (a b q : Nat) :=
  (p = «rabbi-meir» ∨ p = «rabbi-yose-b-chalafta») ∧ (q = a ∨ q = b)

theorem divergence (u : UseCase) : dough «rabbi-meir» u ∧ ¬dough «rabbi-yose-b-chalafta» u := by
  cases u <;> decide

theorem bound (p : Person) (h : p = «rabbi-meir» ∨ p = «rabbi-yose-b-chalafta») (a b k : Nat) :
    (∀ q, possible p a b q → k ≤ q) ↔ k ≤ min a b := by
  simp only [possible,h,true_and]
  constructor
  · intro all
    have ha := all a (.inl rfl)
    have hb := all b (.inr rfl)
    omega
  · intro low q hq
    rcases hq with rfl|rfl <;> omega

theorem attained (a b : Nat) :
    possible «rabbi-meir» a b (min a b) ∧ possible «rabbi-yose-b-chalafta» a b (min a b) := by
  simp [possible]
  omega

end Talmud.BasketGuarantee
