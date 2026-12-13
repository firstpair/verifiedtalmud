import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:1:6. Rabbi Abbahu reports Rabbi Yohanan’s temporary dedication, contrasted with betrothal lacking automatic release.
MODEL: Index by elapsed days and exclude explicit release. Compare duration only and leave the certainty of misuse in dispute.
-/
namespace Talmud.ThirtyDayDedication
open Catalog

def test (v w : Person) (d : Prop) (t : Nat) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ (d → t<30)

theorem criterion (t : Nat) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» False t ∧ ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» True t ↔ 30≤t := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d : Prop) (t k : Nat) (h : test «rabbi-abahu» «rabbi-yochanan-b-napacha» d t) :
    ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» d (t+k) ↔ d ∧ 0<k ∧ 30-t≤k := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ThirtyDayDedication
