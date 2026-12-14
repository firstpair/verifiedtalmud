import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 51b:9. Rav Ashi adduces Rabbi Yehuda’s contrast between a traveler turned back and the residents who stayed.
MODEL: Test two candidate routes to permission, a shared arrangement or a personal basis. Require the report to be explained for the traveler and a representative other resident. Do not assume the personal basis suffices in every case.
-/
namespace Talmud.IndividualDepartureInference
open Catalog

def test (v w : Person) (s d o : Prop) := v=«rav-ashi» ∧ w=«rabbi-yehudah-b-ilai» ∧ ((s ∨ d) ∧ ¬(s ∨ o))

theorem criterion (s d o : Prop) (h : test «rav-ashi» «rabbi-yehudah-b-ilai» s d o) :
    ¬s ∧ (d ↔ ¬o) ∧ ¬test «rav-ashi» «rabbi-yehudah-b-ilai» s o d := by
  simp [test,«rav-ashi»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (s d o p : Prop) (h : test «rav-ashi» «rabbi-yehudah-b-ilai» s d o) :
    (test «rav-ashi» «rabbi-yehudah-b-ilai» p d o ↔ ¬p) ∧ (test «rav-ashi» «rabbi-yehudah-b-ilai» s p o ↔ p) := by
  simp [test,«rav-ashi»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.IndividualDepartureInference
