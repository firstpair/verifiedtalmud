import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 8a:6-8. Rabbi Ḥanina the deputy distinguishes the heifer priest from the High Priest. Meir and Yose each prescribe a single pattern.
MODEL: Read the seven-day schedules as stated before later qualifications. Do not infer general impurity doctrine.
-/
namespace Talmud.SprinklingCalendar
open Catalog

def test (v : Person) (heifer : Prop) (d : Nat) := 1≤d ∧ d≤7 ∧ (v=«rabbi-meir» ∨ d=3 ∨ d=7 ∨ (v=«rabbi-hanina-segan-hakohanim» ∧ heifer))

theorem sandwich (h : Prop) (d : Nat) :
    (test «rabbi-yose-b-chalafta» h d → test «rabbi-hanina-segan-hakohanim» h d) ∧ (test «rabbi-hanina-segan-hakohanim» h d → test «rabbi-meir» h d) := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»,«rabbi-hanina-segan-hakohanim»] at * <;> grind

theorem diagnose (d : Nat) :
    (test «rabbi-hanina-segan-hakohanim» True d ∧ ¬test «rabbi-hanina-segan-hakohanim» False d) ↔ 1≤d ∧ d≤6 ∧ d≠3 := by
  simp [test,«rabbi-hanina-segan-hakohanim»,«rabbi-meir»]; omega

end Talmud.SprinklingCalendar
