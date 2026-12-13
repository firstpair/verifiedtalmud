import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 27a:11. Rabbi Abba bar Zavda reports two explanations of the differing presumptions without assigning their speakers.
MODEL: Represent the political distinction by m and the added factual distinction by f. One reconstruction accepts the former alone and the other needs independent facts. Test adequacy of each offered distinction, not an actual event.
-/
namespace Talmud.DualCaseDistinctions
open Catalog

def test (v : Person) (s m f : Prop) := v=«rebbi-abba-b-zavida» ∧ ((s ∧ m) ∨ (¬s ∧ f))

theorem criterion (m f : Prop) :
    (test «rebbi-abba-b-zavida» True m f ↔ test «rebbi-abba-b-zavida» False m f) ↔ (m ↔ f) := by
  simp [test] at * <;> grind

theorem boundary (s m f : Prop) (q : test «rebbi-abba-b-zavida» s m f) (k : ¬test «rebbi-abba-b-zavida» (¬s) m f) :
    ¬(m ↔ f) ∧ (s ↔ m) := by
  simp [test] at * <;> grind

end Talmud.DualCaseDistinctions
