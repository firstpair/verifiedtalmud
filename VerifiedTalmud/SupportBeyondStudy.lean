import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 7:4:7. Rabbi Tanḥum son of Rabbi Ḥiyya describes learning without support and Rabbi Ḥiyya bar Abba describes support despite lack of means.
MODEL: Compare only the two extreme profiles. The first flag abbreviates all four positive practices and its negation all four absent.
-/
namespace Talmud.SupportBeyondStudy
open Catalog

def test (v : Person) (l a s : Prop) := (v=«rabbi-tanchum-b-chiya» ∧ l ∧ a ∧ ¬s) ∨ (v=«rabbi-chiyya-b-abba» ∧ ¬l ∧ ¬a ∧ s)

theorem criterion (l a s : Prop) (h : test «rabbi-tanchum-b-chiya» l a s ∨ test «rabbi-chiyya-b-abba» l a s) :
    (l ↔ a) ∧ (a ↔ ¬s) := by
  simp [test,«rabbi-tanchum-b-chiya»,«rabbi-chiyya-b-abba»] at * <;> grind

theorem boundary (l a s : Prop) :
    test «rabbi-tanchum-b-chiya» l a s ↔ test «rabbi-chiyya-b-abba» (¬l) (¬a) (¬s) := by
  simp [test,«rabbi-tanchum-b-chiya»,«rabbi-chiyya-b-abba»] at * <;> grind

end Talmud.SupportBeyondStudy
