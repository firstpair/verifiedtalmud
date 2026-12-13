import VerifiedTalmud.Catalog

namespace Talmud.SplitSeven
open Catalog

/- SOURCE: Yoma 70b:5.
MODELING: Compare Yehuda and Elazar son of Shimon as two transmitters. Keep the unnamed antecedent of in his name out of the formalization. -/

def early (p : Person) (morning : Nat) (evening : Nat) := p=«rabbi-elazar-b-shimon» ∧ morning=6 ∧ evening=1

def late (p : Person) (morning : Nat) (evening : Nat) := p=«rabbi-yehudah-b-ilai» ∧ morning=1 ∧ evening=6

theorem invariantDailyCount (morning : Nat) (evening : Nat) : (early «rabbi-elazar-b-shimon» morning evening ∨ late «rabbi-yehudah-b-ilai» morning evening) → morning+evening=7 ∧ 0<morning ∧ 0<evening := by
  unfold early late at *
  grind

theorem recoveringTheReport (morning : Nat) (evening : Nat) : (early «rabbi-elazar-b-shimon» morning evening ∨ late «rabbi-yehudah-b-ilai» morning evening) → (evening<morning ↔ early «rabbi-elazar-b-shimon» morning evening ∧ morning=evening+5) := by
  unfold early late at *
  grind

end Talmud.SplitSeven
