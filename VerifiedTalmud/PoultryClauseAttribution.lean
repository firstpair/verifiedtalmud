import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 104a:2-7. Rav Yosef and Rav Ashi reconcile the clauses on meat with Rabbi Akiva’s understanding of vows.
MODEL: Compare the two reconstructions on birds. Record whether Rabbi Akiva’s position is followed for vows and for cooking respectively and whether the latter prohibition is taken to be Torah law.
-/
namespace Talmud.PoultryClauseAttribution
open Catalog

def test (v w : Person) (n c t : Prop) := w=«rabbi-akiva» ∧ n ∧ ((v=«rav-yosef-b-chiyya» ∧ ¬c ∧ t) ∨ (v=«rav-ashi» ∧ c ∧ ¬t))

theorem criterion (n c t : Prop) :
    (test «rav-yosef-b-chiyya» «rabbi-akiva» n c t ∨ test «rav-ashi» «rabbi-akiva» n c t) ↔ n ∧ (c ↔ ¬t) := by
  simp [test,«rav-yosef-b-chiyya»,«rav-ashi»,«rabbi-akiva»] at * <;> grind

theorem boundary (n c t : Prop) :
    test «rav-yosef-b-chiyya» «rabbi-akiva» n c t ↔ test «rav-ashi» «rabbi-akiva» n (¬c) (¬t) := by
  simp [test,«rav-yosef-b-chiyya»,«rav-ashi»,«rabbi-akiva»] at * <;> grind

end Talmud.PoultryClauseAttribution
