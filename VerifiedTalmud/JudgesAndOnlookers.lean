import VerifiedTalmud.Catalog
/-! 12:6:1. Only persons present for the response at halitzah. Judges assumed present. -/
namespace Talmud.JudgesAndOnlookers
open Catalog

def answer (t : Option Person) (judge present : Prop) :=
  judge ∨ (t = some «rabbi-yehudah-b-ilai» ∧ present)

theorem contrast (j p : Prop) : answer (some «rabbi-yehudah-b-ilai») j p ∧ ¬ answer none j p ↔ p ∧ ¬ j := by
  simp [answer]
  grind

theorem extendsRule (j p : Prop) : answer none j p → answer (some «rabbi-yehudah-b-ilai») j p := by
  simp [answer]
  exact Or.inl

end Talmud.JudgesAndOnlookers
