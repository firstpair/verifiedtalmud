import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 1:5:1. Eliezer's training exception and snake qualification. Compare damages under the two statuses.
MODEL: Listed animals only, nonnegative damages in half units, with value cap for the lower status.
-/
namespace Talmud.TrainedException
open Catalog

def due (v : Person) (trained snake : Bool) (loss cap : Nat) :=
  if v = «rabbi-eliezer-b-hyrcanus» ∧ trained ∧ ¬ snake then min loss (2*cap)
  else 2*loss

theorem changes (t s : Bool) (d c : Nat) :
    due «rabbi-eliezer-b-hyrcanus» t s d c < 2*d ↔ t ∧ ¬ s ∧ 0 < d := by
  cases t <;> cases s <;> simp [due] <;> omega

theorem capTest (d c : Nat) :
    due «rabbi-eliezer-b-hyrcanus» true false d c < d ↔ 2*c < d := by
  simp [due]; omega

theorem unchanged (t : Bool) (d c : Nat) :
    due «rabbi-eliezer-b-hyrcanus» t true d c =
       due «rabbi-eliezer-b-hyrcanus» false false d c := by
  simp [due]

end Talmud.TrainedException
