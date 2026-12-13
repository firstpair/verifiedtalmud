import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 3:7:18. Rabbi Yaakov bar Idi invokes publicly known discipleship to answer Rabbi Yohanan’s attribution complaint.
MODEL: Compare public recognition with an explicit-credit requirement. A known teacher can be identifiable without express citation, leaving the desire for spoken credit unresolved.
-/
namespace Talmud.TeacherAttributionAnalogy
open Catalog

def test (v w : Person) (r e k : Prop) := v=«rabbi-yaakov-b-idi» ∧ w=«rabbi-yochanan-b-napacha» ∧ (e ∨ ¬r ∧ k)

theorem criterion (e k : Prop) :
    test «rabbi-yaakov-b-idi» «rabbi-yochanan-b-napacha» False e k ∧ ¬test «rabbi-yaakov-b-idi» «rabbi-yochanan-b-napacha» True e k ↔ k ∧ ¬e := by
  simp [test,«rabbi-yaakov-b-idi»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (r k : Prop) :
    test «rabbi-yaakov-b-idi» «rabbi-yochanan-b-napacha» r True k ∧ ¬test «rabbi-yaakov-b-idi» «rabbi-yochanan-b-napacha» r False k ↔ r ∨ ¬k := by
  simp [test,«rabbi-yaakov-b-idi»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TeacherAttributionAnalogy
