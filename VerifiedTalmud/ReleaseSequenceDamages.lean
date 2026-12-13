import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 4:4:5. Reish Lakish’s reported explanation ties payment for the second event to freedom already effective after the first.
MODEL: Compare immediate and document-dependent release at distinct times. Only the order of events and effective freedom are modeled.
-/
namespace Talmud.ReleaseSequenceDamages
open Catalog

def test (v : Person) (first second document : Nat) (needs : Prop) := v=«rabbi-shimon-b-lakish» ∧ first<second ∧ (needs → document<second)

theorem criterion (f s d : Nat) :
    test «rabbi-shimon-b-lakish» f s d False ∧ ¬test «rabbi-shimon-b-lakish» f s d True ↔ f<s ∧ s≤d := by
  simp [test] at * <;> grind

theorem boundary (f s d : Nat) (h : f≤d) :
    test «rabbi-shimon-b-lakish» f s d True ↔ d<s := by
  simp [test] at * <;> grind

end Talmud.ReleaseSequenceDamages
