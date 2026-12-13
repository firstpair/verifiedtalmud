import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:1:13. Rabbi Yehuda’s argument is challenged because extending a category imports a later leniency as well as an initial restriction.
MODEL: Test uniform transfer of the two effects, leaving the independent textual derivation aside.
-/
namespace Talmud.BirthInferenceReversal
open Catalog

def test (v : Person) (t r l : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((t → r ∧ l))

theorem criterion (t r l : Prop) (q : test «rabbi-yehudah-b-ilai» t r l) (h : ¬l) :
    ¬t ∧ (r → ¬test «rabbi-yehudah-b-ilai» True r l) := by
  simp [test] at * <;> grind

theorem boundary (r l : Prop) :
    test «rabbi-yehudah-b-ilai» False r l ∧ test «rabbi-yehudah-b-ilai» True r l ↔ r ∧ l := by
  simp [test] at * <;> grind

end Talmud.BirthInferenceReversal
