import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:1:2. Ḥiyya bar Abba cites worship in Rome. An objection limits the ban locally and Yose extends it to the kind everywhere.
MODEL: Compare the two responses for one kind in two locations without attributing either response to Ḥiyya.
-/
namespace Talmud.RomanWorshipExtension
open Catalog

def test (v : Person) (byKind localSite elsewhere : Prop) := v=«rabbi-chiyya-b-abba» ∧ (localSite ∨ byKind ∧ elsewhere)

theorem criterion (l e : Prop) :
    test «rabbi-chiyya-b-abba» True l e ∧ ¬test «rabbi-chiyya-b-abba» False l e ↔ e ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (l e : Prop) :
    (test «rabbi-chiyya-b-abba» False l e ↔ test «rabbi-chiyya-b-abba» False e l) ∧ test «rabbi-chiyya-b-abba» True l e ↔ l ∧ e := by
  simp [test] at * <;> grind

end Talmud.RomanWorshipExtension
