import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 3:9:3. Rabbi Abbahu reports Resh Lakish’s appeal to one full spelling for the entire passage.
MODEL: Track full spelling locally, an exemplar elsewhere, and an independently accepted transfer principle. No conclusions about penalties.
-/
namespace Talmud.CompleteSpellingInference
open Catalog

def test (v w : Person) (l e t : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-shimon-b-lakish» ∧ (l ∨ (e ∧ t))

theorem criterion (l e : Prop) :
    test «rabbi-abahu» «rabbi-shimon-b-lakish» l e True ∧ ¬test «rabbi-abahu» «rabbi-shimon-b-lakish» l e False ↔ ¬l ∧ e := by
  simp [test,«rabbi-abahu»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (l e t : Prop) (q : test «rabbi-abahu» «rabbi-shimon-b-lakish» l e t) (h : ¬l) :
    test «rabbi-abahu» «rabbi-shimon-b-lakish» False e t ∧ test «rabbi-abahu» «rabbi-shimon-b-lakish» e False False ∧ ¬test «rabbi-abahu» «rabbi-shimon-b-lakish» False False t := by
  simp [test,«rabbi-abahu»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.CompleteSpellingInference
