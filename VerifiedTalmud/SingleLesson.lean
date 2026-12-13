import VerifiedTalmud.Catalog

namespace Talmud.SingleLesson
open Catalog

/- SOURCE: Eruvin 53a:12.
MODELING: Yohanan reports one matter in this Mishnah over eighteen days. Isolate one learning day without excluding other subjects. -/

def stay (p : Person) (before : Nat) (after : Nat) (learned : Nat) := p=«rabbi-yochanan-b-napacha» ∧ before+1+after=18 ∧ learned=1

theorem unequalSides (before : Nat) (after : Nat) (learned : Nat) : stay «rabbi-yochanan-b-napacha» before after learned → before≠after := by
  unfold stay at *
  grind

theorem longerInterval (before : Nat) (after : Nat) (learned : Nat) : stay «rabbi-yochanan-b-napacha» before after learned → (before≥9 ↔ after<9) := by
  unfold stay at *
  grind

end Talmud.SingleLesson
