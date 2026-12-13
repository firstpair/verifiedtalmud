import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 64b:9-14. Rabban Gamliel’s journey is distinguished by riding rather than walking and his ruling comes after sitting down.
MODEL: Separate an objection about travel on foot from the requirement to be seated when ruling. Model whether both objections are answered in the narrative only. No claim about actual sobriety.
-/
namespace Talmud.MountedTravelDistinction
open Catalog

def test (v : Person) (f m s r : Prop) := v=«rabban-gamliel» ∧ ((f → m) ∧ s ∧ (s → ¬r))

theorem criterion (f m s r : Prop) (q : test «rabban-gamliel» f m s r) (h : f) :
    m ∧ ¬r ∧ ¬test «rabban-gamliel» f r s r := by
  simp [test] at * <;> grind

theorem boundary (f s r : Prop) :
    test «rabban-gamliel» f True s r ∧ ¬test «rabban-gamliel» f False s r ↔ f ∧ s ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.MountedTravelDistinction
