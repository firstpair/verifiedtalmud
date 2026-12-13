import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 4:8:1-2. Jonah interprets a quarter as the olives projected from the buds, rather than the buds themselves.
MODEL: Compare the two thresholds before tithing maturity. Scale one qab to one hundred units. No conversion factor between buds and fruits is presumed.
-/
namespace Talmud.ProjectedOlives
open Catalog

def reached (v : Option Person) (buds crop : Nat) :=
  25 ≤ if v=some «rabbi-yonah» then crop else buds

theorem test (b c : Nat) :
    ¬(reached (some «rabbi-yonah») b c ↔ reached none b c) ↔ min b c<25 ∧ 25≤max b c := by
  simp [reached]; omega

theorem margin (b c e : Nat) :
    (∀ x, c≤x+e → x≤c+e → reached (some «rabbi-yonah») b x) ↔ c≥25+e := by
  simp [reached]; constructor
  · intro k; have a:=k (c-e) (by omega) (by omega); omega
  · intros; omega

end Talmud.ProjectedOlives
