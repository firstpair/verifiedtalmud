import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 13a:3-6. Rabbi Yoḥanan and Rabbi Elazar pair different demands with different minimum awards.
MODEL: Test when a proposed demand creates a real difference from the floor, with the floor varied independently.
-/
namespace Talmud.ContractFloorPair
open Catalog

def test (v : Person) (floor : Nat) := floor<(if v=«rabbi-yochanan-b-napacha» then 200 else 100)

theorem collapse (f : Nat) :
    test «rabbi-yochanan-b-napacha» f ∧ ¬test «rabbi-elazar-b-pedat» f ↔ 100≤f ∧ f<200 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> omega

theorem adjust (f : Nat) :
    test «rabbi-yochanan-b-napacha» (f+100) ↔ test «rabbi-elazar-b-pedat» f := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> omega

end Talmud.ContractFloorPair
