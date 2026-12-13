import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 28b:26-27. Rabbi Yohanan’s ruling is transmitted as accepting Rabbi Yose HaGelili’s reading concerning a formerly related judge.
MODEL: Model one kinship interval with the end date as the first eligible date. Only this ground of exclusion is tested.
-/
namespace Talmud.FormerKinRequalification
open Catalog

def test (v w : Person) (a b t : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yose-hagelili» ∧ (a<b ∧ (t<a ∨ b≤t))

theorem criterion (a b t : Nat) (q : a<b) :
    ¬test «rabbi-yochanan-b-napacha» «rabbi-yose-hagelili» a b t ↔ a≤t ∧ t<b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yose-hagelili»] at * <;> grind

theorem boundary (a b t : Nat) (q : a<b) :
    ¬test «rabbi-yochanan-b-napacha» «rabbi-yose-hagelili» a b t ∧ test «rabbi-yochanan-b-napacha» «rabbi-yose-hagelili» a b (t+1) ↔ t+1=b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yose-hagelili»] at * <;> grind

end Talmud.FormerKinRequalification
