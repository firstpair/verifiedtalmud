import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 4:6:8. Rabbi Yose ben Halafta distinguishes two apparently identical olive-crown dreams by season.
MODEL: Reconstruct only the two reported interpretations, using flowering versus beating time and elevation versus the adverse reading. No predictive claim.
-/
namespace Talmud.OliveCrownSeasons
open Catalog

def test (v : Person) (b e : Prop) := v=«rabbi-yose-b-chalafta» ∧ ((b → e) ∧ (¬b → ¬e))

theorem criterion (b c d e : Prop) (h : test «rabbi-yose-b-chalafta» b d) (q : test «rabbi-yose-b-chalafta» c e) :
    (d ↔ e) ↔ (b ↔ c) := by
  simp [test] at * <;> grind

theorem boundary (b c : Prop) :
    (test «rabbi-yose-b-chalafta» b True ∧ test «rabbi-yose-b-chalafta» c False) ↔ b ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.OliveCrownSeasons
