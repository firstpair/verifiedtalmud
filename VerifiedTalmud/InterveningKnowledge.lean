import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 71b:1. Rav Huna invokes Rabban Gamliel’s refusal to divide half measures by intervening awareness.
MODEL: Use one kind and dish with awareness between two individually subthreshold quantities. Generalize the two halves to a common integral scale.
-/
namespace Talmud.InterveningKnowledge
open Catalog

def test (v : Person) (unit a b : Nat) := v=«rabban-gamliel» ∧ a<unit ∧ b<unit ∧ unit≤a+b

theorem recover (n a b : Nat) (h : a<n) :
    test «rabban-gamliel» n a b ↔ n-a≤b ∧ b<n := by
  simp [test] at * <;> omega

theorem essential (n a b : Nat) (h : test «rabban-gamliel» n a b) :
    0<a ∧ 0<b ∧ a+b≤2*n-2 := by
  simp [test] at * <;> omega

end Talmud.InterveningKnowledge
