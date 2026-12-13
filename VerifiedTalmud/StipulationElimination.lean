import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 3:7:10. The discussion tests a stipulation-dependent permission against Rabbi Meir, Rabbi Shimon and Rabbi Yehuda.
MODEL: For the tablet in question compare unconditional refusal, unconditional permission and permission conditioned on a stipulation, respectively. Exclude the repugnant lamp.
-/
namespace Talmud.StipulationElimination
open Catalog

def test (v : Person) (p s : Prop) := (v=«rabbi-meir» ∧ ¬p) ∨ (v=«shimon-bar-yochai» ∧ p) ∨ (v=«rabbi-yehudah-b-ilai» ∧ (p ↔ s))

theorem criterion (x : Person) :
    test x True True ∧ test x False False ↔ x=«rabbi-yehudah-b-ilai» := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (p s : Prop) (h : test «rabbi-yehudah-b-ilai» p s) :
    (test «rabbi-meir» p s ↔ ¬s) ∧ (test «shimon-bar-yochai» p s ↔ s) := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.StipulationElimination
