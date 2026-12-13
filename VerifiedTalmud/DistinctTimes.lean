import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 70b:10-12. Shmuel’s two rulings are reconciled by distinguishing present life from eventual death.
MODEL: Use strictly ordered observation and future endpoints. Model temporal consistency alone.
-/
namespace Talmud.DistinctTimes
open Catalog

def test (v : Person) (now death later : Nat) := v=«shmuel-(amora)» ∧ now<death ∧ death≤later

theorem feasible (a b : Nat) :
    (∃ d, test «shmuel-(amora)» a d b) ↔ a<b := by
  constructor
  · rintro ⟨d,h⟩; simp [test] at h; omega
  · intro h; exact ⟨b,by simp [test,h]⟩

theorem unique (a d : Nat) :
    test «shmuel-(amora)» a d (a+1) ↔ d=a+1 := by
  simp [test] at * <;> omega

end Talmud.DistinctTimes
