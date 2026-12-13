import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 4:4:8. Rabbi Hanina bar Pappa’s regrowth distinction faces the cabbage counterexample.
MODEL: Interpret the reply as using trunk regrowth for doubtful species only. Otherwise use the known classification. Assume the trunk and root alternatives exhaustive for the doubtful examples.
-/
namespace Talmud.CabbageRegrowthChallenge
open Catalog

def test (v : Person) (d k t : Prop) := v=«rabbi-hanina-b-pappa» ∧ ((d ∧ t ∨ ¬d ∧ k))

theorem criterion (d k t : Prop) :
    (test «rabbi-hanina-b-pappa» d k t ↔ test «rabbi-hanina-b-pappa» d k (¬t)) ↔ ¬d := by
  simp [test] at * <;> grind

theorem boundary (d k t : Prop) (h : t) (q : ¬test «rabbi-hanina-b-pappa» d k t) :
    ¬d ∧ ¬k ∧ test «rabbi-hanina-b-pappa» True k t := by
  simp [test] at * <;> grind

end Talmud.CabbageRegrowthChallenge
