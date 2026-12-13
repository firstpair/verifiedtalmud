import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 4:4:4. Rabbi Abbahu’s report from Rabbi Yohanan on renunciation contrasts with the escape report.
MODEL: Read אינו רשאי literally in the report before Rabbi Zeira’s question, which instead speaks of need. Let e denote escape, s permission to resume service, a authority to issue the document and n requirement to do so. Require authority for an obligation.
-/
namespace Talmud.EscapeRenunciationReports
open Catalog

def test (v w : Person) (e s a n : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ (¬s ∧ (e → n) ∧ (¬e → ¬a) ∧ (n → a))

theorem criterion (e s a n : Prop) (q : test «rabbi-abahu» «rabbi-yochanan-b-napacha» e s a n) :
    (e ↔ a) ∧ (a ↔ n) := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s a n : Prop) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» True s a n ∧ ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» False s a n ↔ ¬s ∧ a ∧ n := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.EscapeRenunciationReports
