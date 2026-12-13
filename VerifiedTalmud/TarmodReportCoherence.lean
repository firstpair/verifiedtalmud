import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 16b:1-2. Rabbi Yohanan’s inference concerning Tarmod is tested against his rule for anonymous Mishnah.
MODEL: Separate what the anonymous teaching implies from its authority and his personal acceptance. The consistency test is for a single transmission, as the text allows different reporters.
-/
namespace Talmud.TarmodReportCoherence
open Catalog

def test (v : Person) (i a l : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((i ∧ a → l))

theorem criterion (i a l : Prop) (h : test «rabbi-yochanan-b-napacha» i a l) (q : i) (r : ¬l) :
    ¬a ∧ ¬test «rabbi-yochanan-b-napacha» i True l := by
  simp [test] at * <;> grind

theorem boundary (i a l : Prop) (q : ¬test «rabbi-yochanan-b-napacha» i a l) :
    test «rabbi-yochanan-b-napacha» i False l ∧ test «rabbi-yochanan-b-napacha» False a l ∧ i ∧ a := by
  simp [test] at * <;> grind

end Talmud.TarmodReportCoherence
