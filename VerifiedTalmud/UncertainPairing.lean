import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:3:1. Eliezer treats combinations involving doubtful status differently from combinations of certain cases.
MODEL: Within the listed class only, test the resulting status relation for pairs. The term certain is the passage's legal classification.
-/
namespace Talmud.UncertainPairing
open Catalog

def allowed (v : Person) (certainA certainB : Prop) :=
  v = «rabbi-eliezer-b-hyrcanus» ∧ certainA ∧ certainB

theorem compose (a b c : Prop)
    (x : allowed «rabbi-eliezer-b-hyrcanus» a b) (y : allowed «rabbi-eliezer-b-hyrcanus» b c) :
    allowed «rabbi-eliezer-b-hyrcanus» a c := by
  exact ⟨rfl,x.2.1,y.2.2⟩

theorem change (a b : Prop) :
    (¬ allowed «rabbi-eliezer-b-hyrcanus» a b ∧ allowed «rabbi-eliezer-b-hyrcanus» True b)
    ↔ ¬ a ∧ b := by
  simp [allowed]
  grind

theorem simultaneous :
    ¬ allowed «rabbi-eliezer-b-hyrcanus» True False ∧
    ¬ allowed «rabbi-eliezer-b-hyrcanus» False True ∧ allowed «rabbi-eliezer-b-hyrcanus» True True := by
  simp [allowed]

end Talmud.UncertainPairing
