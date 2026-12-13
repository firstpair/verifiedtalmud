import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 1:4:5. Rabbi Tanḥuma questions the grave reading because the rebuke addresses a lesser offense.
MODEL: State the interpretive premise explicitly that an adequate rebuke of the lesser would also mention a known greater offense.
-/
namespace Talmud.LesserRebukeArgument
open Catalog

def test (v : Person) (g l h : Prop) := v=«rabbi-tanhuma-b-abba» ∧ ((g ∧ l → h))

theorem criterion (g l h : Prop) (q : test «rabbi-tanhuma-b-abba» g l h) (k : l) (r : ¬h) :
    ¬g := by
  simp [test] at * <;> grind

theorem boundary (l h : Prop) :
    test «rabbi-tanhuma-b-abba» False l h ∧ ¬test «rabbi-tanhuma-b-abba» True l h ↔ l ∧ ¬h := by
  simp [test] at * <;> grind

end Talmud.LesserRebukeArgument
