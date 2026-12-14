import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:1:15. Rabbi Yehoshua ben Levi and Rabbi Yohanan measure immediacy by ordinary and teacher greetings respectively.
MODEL: Use inclusive cutoffs for the garment-tearing case, assuming the teacher greeting takes no less time than the ordinary one. The predicate records exemption from repetition.
-/
namespace Talmud.GreetingIntervalChoice
open Catalog

def test (v : Person) (a b t : Nat) := a≤b ∧ (v=«rabbi-yehoshua-b-levi» ∧ t≤a ∨ v=«rabbi-yochanan-b-napacha» ∧ t≤b)

theorem criterion (a b t : Nat) :
    test «rabbi-yochanan-b-napacha» a b t ∧ ¬test «rabbi-yehoshua-b-levi» a b t ↔ a<t ∧ t≤b := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b t : Nat) (h : test «rabbi-yochanan-b-napacha» a b t) :
    test «rabbi-yehoshua-b-levi» a b t ↔ b-a≤b-t := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.GreetingIntervalChoice
