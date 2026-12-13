import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 18a:9-12. Rabbi Meir is placed with Rabbi Eliezer on whether a prior established prohibition is necessary for a provisional offering.
MODEL: In the cited example separate immediate evidence, carrying definite liability, from the later uncertain finding. Contrast an added requirement of prior establishment with the proposed shared reading.
-/
namespace Talmud.ProvisionalDoubtAlternative
open Catalog

def test (v w : Person) (i d r : Prop) := v=«rabbi-meir» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ (¬i ∧ (r → d))

theorem criterion (i d : Prop) :
    test «rabbi-meir» «rabbi-eliezer-b-hyrcanus» i d False ∧ ¬test «rabbi-meir» «rabbi-eliezer-b-hyrcanus» i d True ↔ ¬i ∧ ¬d := by
  simp [test,«rabbi-meir»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (d r : Prop) :
    (test «rabbi-meir» «rabbi-eliezer-b-hyrcanus» False d r ↔ test «rabbi-meir» «rabbi-eliezer-b-hyrcanus» False (¬d) r) ↔ ¬r := by
  simp [test,«rabbi-meir»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.ProvisionalDoubtAlternative
