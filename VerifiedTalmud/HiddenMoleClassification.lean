import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 2:4:5. Rabbi Hama bar Uqba reports Rabbi Yose ben Hanina’s facial qualification, followed by distinctions of size, hair and concealment.
MODEL: Test availability of this particular objection only. Hair or large size extends classification beyond the face, while an open mark defeats the claim.
-/
namespace Talmud.HiddenMoleClassification
open Catalog

def test (v w : Person) (f l h c : Prop) := v=«rebbi-hamai-b-uqba» ∧ w=«rabbi-yose-b-chanina» ∧ (c ∧ (f ∨ l ∨ h))

theorem criterion (l h c : Prop) :
    test «rebbi-hamai-b-uqba» «rabbi-yose-b-chanina» True l h c ∧ ¬test «rebbi-hamai-b-uqba» «rabbi-yose-b-chanina» False l h c ↔ c ∧ ¬l ∧ ¬h := by
  simp [test,«rebbi-hamai-b-uqba»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (f l h c : Prop) (q : test «rebbi-hamai-b-uqba» «rabbi-yose-b-chanina» f l h c) :
    test «rebbi-hamai-b-uqba» «rabbi-yose-b-chanina» False l h c ∨ test «rebbi-hamai-b-uqba» «rabbi-yose-b-chanina» f False False c := by
  simp [test,«rebbi-hamai-b-uqba»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.HiddenMoleClassification
