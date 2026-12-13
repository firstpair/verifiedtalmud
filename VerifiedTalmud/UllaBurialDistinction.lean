import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 12:3:15. Ulla distinguishes where one dies from subsequent transport to the Land.
MODEL: Model the two proposed standards of location, not an assertion of reward. Assume later transfer can change burial location but not the site of death.
-/
namespace Talmud.UllaBurialDistinction
open Catalog

def test (v : Person) (b d t : Prop) := v=«ulla» ∧ (d ∨ (b ∧ t))

theorem criterion (d t : Prop) :
    test «ulla» True d t ∧ ¬test «ulla» False d t ↔ ¬d ∧ t := by
  simp [test] at * <;> grind

theorem boundary (b d : Prop) :
    (test «ulla» b d True ↔ test «ulla» b d False) ↔ ¬b ∨ d := by
  simp [test] at * <;> grind

end Talmud.UllaBurialDistinction
