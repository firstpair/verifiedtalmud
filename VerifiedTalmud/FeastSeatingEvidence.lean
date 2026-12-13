import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 153a:6-8. Rabban Yohanan ben Zakkai and Rabbi Meir differ over where unprepared servants wait.
MODEL: Use p for preparation, s for seating and e for eating. Both accounts restrict eating to the ready.
-/
namespace Talmud.FeastSeatingEvidence
open Catalog

def test (v : Person) (p s e : Prop) := (p ↔ e) ∧ ((v=«rabban-yochanan-b-zakkai» ∧ (s ↔ p)) ∨ (v=«rabbi-meir» ∧ s))

theorem criterion (p s e : Prop) :
    test «rabban-yochanan-b-zakkai» p s e ∧ test «rabbi-meir» p s e ↔ p ∧ s ∧ e := by
  simp [test,«rabban-yochanan-b-zakkai»,«rabbi-meir»] at * <;> grind

theorem boundary (p s e : Prop) (q : test «rabban-yochanan-b-zakkai» p s e ∨ test «rabbi-meir» p s e) :
    (¬s → ¬e ∧ test «rabban-yochanan-b-zakkai» p s e) ∧ (s ∧ ¬e → test «rabbi-meir» p s e ∧ ¬p) := by
  simp [test,«rabban-yochanan-b-zakkai»,«rabbi-meir»] at * <;> grind

end Talmud.FeastSeatingEvidence
