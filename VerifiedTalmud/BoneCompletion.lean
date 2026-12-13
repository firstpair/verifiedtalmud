import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 23a:8-9. Rabbi Yoḥanan counts attached bone toward an olive-bulk. Reish Lakish excludes it.
MODEL: Use additive nonnegative volume units. Test only this quantity condition.
-/
namespace Talmud.BoneCompletion
open Catalog

def test (v : Person) (unit meat bone : Nat) := unit≤meat+(if v=«rabbi-yochanan-b-napacha» then bone else 0)

theorem gap (u m b : Nat) :
    (test «rabbi-yochanan-b-napacha» u m b ∧ ¬test «rabbi-shimon-b-lakish» u m b) ↔ 0<u-m ∧ u-m≤b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

theorem exchange (u m b k : Nat)  :
    (test «rabbi-yochanan-b-napacha» u (m+k) (b-k) ∧ test «rabbi-shimon-b-lakish» u (m+k) (b-k)) ↔ u-m≤k := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

end Talmud.BoneCompletion
