import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 12a:15-19. Rav Sheshet’s objection invokes Rav Yosef’s unique double bond case, answered by distinguishing the requirement of release.
MODEL: Track two readings of the exclusion. d marks the double bond, r the reply instead of the objection, b a bar on levirate marriage and c a required release. The comparison concerns the rival alone.
-/
namespace Talmud.RivalWifeExclusion
open Catalog

def test (v w : Person) (d r b c : Prop) := v=«rav-sheshet» ∧ w=«rav-yosef-b-chiyya» ∧ ((c ↔ d) ∧ (b ↔ d ∨ r))

theorem criterion (d b c : Prop) :
    test «rav-sheshet» «rav-yosef-b-chiyya» d False b c ∧ test «rav-sheshet» «rav-yosef-b-chiyya» d True b c ↔ d ∧ b ∧ c := by
  simp [test,«rav-sheshet»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (d r b c : Prop) (q : test «rav-sheshet» «rav-yosef-b-chiyya» d r b c) :
    (b ∧ ¬c ↔ ¬d ∧ r) ∧ (¬b → ¬c) := by
  simp [test,«rav-sheshet»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.RivalWifeExclusion
