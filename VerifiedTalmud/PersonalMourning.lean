import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 25b:11. Rabbi Ammi observed seven and thirty for Rabbi Yoḥanan, whose transmitted teacher rule requires one day.
MODEL: Use nested intervals beginning at day one. The longer practice is expressly personal.
-/
namespace Talmud.PersonalMourning
open Catalog

def test (v : Person) (firstStage : Bool) := if v=«rabbi-ammi» then (if firstStage then 7 else 30) else 1

theorem interval (n : Nat) :
    (test «rabbi-yochanan-b-napacha» true<n ∧ n≤test «rabbi-ammi» true) ↔ 2≤n ∧ n≤7 := by
  simp [test,«rabbi-ammi»,«rabbi-yochanan-b-napacha»] at * <;> omega

theorem extension (n : Nat) :
    test «rabbi-ammi» true+n=test «rabbi-ammi» false ↔ n=23 := by
  simp [test] at * <;> omega

end Talmud.PersonalMourning
