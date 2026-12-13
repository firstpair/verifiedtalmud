import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 37a:2. Rabban Shimon ben Gamliel requires two movements while the Sages accept either or a tail movement.
MODEL: Test only the first general comparison in the mishna.
-/
namespace Talmud.TailOrLimbs
open Catalog

def test (v : Person) (front rear : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ front ∧ rear

theorem criterion (f r t : Prop) :
    ((f ∨ r ∨ t) ∧ ¬test «rabban-shimon-b-gamliel-(ii)» f r) ↔ (f ∧ ¬r) ∨ (r ∧ ¬f) ∨ (t ∧ ¬f ∧ ¬r) := by
  simp [test] at * <;> grind

theorem boundary (f r t : Prop) :
    (¬test «rabban-shimon-b-gamliel-(ii)» f r ∧ (test «rabban-shimon-b-gamliel-(ii)» True r ∨ test «rabban-shimon-b-gamliel-(ii)» f True) ∧ (f ∨ r ∨ t)) ↔ (f ∧ ¬r) ∨ (r ∧ ¬f) := by
  simp [test] at * <;> grind

end Talmud.TailOrLimbs
