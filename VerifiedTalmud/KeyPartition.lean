import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:9:1. Meir’s ten-handbreadth condition applies in either crossing direction.
MODEL: Test this partition requirement alone over a sequence of proposed actions, each with a starting and ending domain.
-/
namespace Talmud.KeyPartition
open Catalog

def passes (v : Person) (start finish : Bool) (height : Nat) :=
  v=«rabbi-meir» ∧ (start=finish ∨ 10≤height)

theorem uniform (a b : Nat → Bool) (h : Nat) :
    (∀ i, passes «rabbi-meir» (a i) (b i) h) ↔ 10≤h ∨ a=b := by
  constructor
  · intro k
    by_cases t : 10≤h
    · exact Or.inl t
    · exact Or.inr (funext fun i => (k i).2.resolve_right t)
  · rintro (k|k) i
    · exact ⟨rfl,Or.inr k⟩
    · exact ⟨rfl,Or.inl (congrFun k i)⟩

theorem increment (a b : Bool) (h : Nat) :
    (passes «rabbi-meir» a b (h+1) ∧ ¬passes «rabbi-meir» a b h) ↔ a≠b ∧ h=9 := by
  simp [passes]; grind

end Talmud.KeyPartition
