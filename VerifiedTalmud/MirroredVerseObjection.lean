import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 1:1:10. Rabbi Benjamin bar Giddel reverses the proposed direction of comparison between the two verses.
MODEL: Test literal transfer of levirate scope in either direction against distinct starting contexts. Do not infer disagreement about the final law.
-/
namespace Talmud.MirroredVerseObjection
open Catalog

def test (v : Person) (a b x : Prop) := v=«rabbi-binyamin-b-giddel» ∧ ((x → (a ↔ b)))

theorem criterion (a b : Prop) :
    test «rabbi-binyamin-b-giddel» a b False ∧ ¬test «rabbi-binyamin-b-giddel» a b True ↔ (a ↔ ¬b) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (h : ¬test «rabbi-binyamin-b-giddel» a b True) :
    test «rabbi-binyamin-b-giddel» a (¬b) True ∧ test «rabbi-binyamin-b-giddel» (¬a) b True ∧ ¬test «rabbi-binyamin-b-giddel» (¬a) (¬b) True := by
  simp [test] at * <;> grind

end Talmud.MirroredVerseObjection
