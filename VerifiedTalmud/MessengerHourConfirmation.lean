import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 34b:27. The messengers record Rabbi Ḥanina ben Dosa’s announcement and Rabban Gamliel confirms the same hour.
MODEL: Use exact hour indices and nonnegative recording and reporting delays without inferring causation.
-/
namespace Talmud.MessengerHourConfirmation
open Catalog

def test (v : Person) (t d r : Nat) := (v=«rabbi-chanina-b-dosa» ∧ t+d=r) ∨ (v=«rabban-gamliel» ∧ t=r)

theorem criterion (t d r : Nat) (h : test «rabbi-chanina-b-dosa» t d r) :
    test «rabban-gamliel» t d r ↔ d=0 := by
  simp [test,«rabbi-chanina-b-dosa»,«rabban-gamliel»] at * <;> grind

theorem boundary (t d r x : Nat) (h : test «rabbi-chanina-b-dosa» t d r) (k : test «rabban-gamliel» x d r) :
    t≤x ∧ x-t=d := by
  simp [test,«rabbi-chanina-b-dosa»,«rabban-gamliel»] at * <;> grind

end Talmud.MessengerHourConfirmation
