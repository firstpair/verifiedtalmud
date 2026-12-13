import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:3:7. Rabbi Yoḥanan places the blessing before the act and Yose ben Nehorai after it, without waiting for an additional inspection.
MODEL: Compare temporal windows assuming a successful act and a later optional inspection. The presumption addresses delay only.
-/
namespace Talmud.BlessingPresumption
open Catalog

def test (v : Person) (act checkTime blessing : Nat) := act<checkTime ∧ (v=«rabbi-yochanan-b-napacha» ∧ blessing<act ∨ v=«rebbi-yose-b-rebbi-nahorai» ∧ act<blessing)

theorem criterion (a c x y : Nat) (h : test «rabbi-yochanan-b-napacha» a c x) (k : test «rebbi-yose-b-rebbi-nahorai» a c y) :
    x+2≤y ∧ ¬test «rabbi-yochanan-b-napacha» a c y := by
  simp [test,«rabbi-yochanan-b-napacha»,«rebbi-yose-b-rebbi-nahorai»] at * <;> grind

theorem boundary (a c : Nat) :
    (∃ y, test «rebbi-yose-b-rebbi-nahorai» a c y ∧ y<c) ↔ a+2≤c := by
  constructor
  · rintro ⟨y,h,q⟩
    simp [test,«rabbi-yochanan-b-napacha»,«rebbi-yose-b-rebbi-nahorai»] at h <;> omega
  · intro h
    exact ⟨a+1,by simp [test,«rabbi-yochanan-b-napacha»,«rebbi-yose-b-rebbi-nahorai»] <;> omega⟩

end Talmud.BlessingPresumption
