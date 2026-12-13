import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:2:6. Rabbi Yohanan’s account gives each line four plus four watches before eight more are found from Eleazar alone.
MODEL: Model an allocation of the last eight with no new contribution from Ithamar.
-/
namespace Talmud.ThirdWatchExpansion
open Catalog

def test (v : Person) (e i : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (e+i=8 ∧ i=0)

theorem criterion (e i : Nat) (h : test «rabbi-yochanan-b-napacha» e i) :
    8+e=2*(8+i) ∧ 8+e+(8+i)=24 := by
  simp [test] at * <;> grind

theorem boundary (e i : Nat) (h : e+i=8) :
    test «rabbi-yochanan-b-napacha» e i ↔ (8+i)*2=8+e := by
  simp [test] at * <;> grind

end Talmud.ThirdWatchExpansion
