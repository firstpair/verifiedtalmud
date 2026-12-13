import VerifiedTalmud.Catalog

namespace Talmud.LatePreparationReport
open Catalog

/- SOURCE: Shabbat 115a:1.
MODELING: Use the parenthesized weekday qualification for Yohanan's reported rule. Compare the time restriction with the later reported blanket ban, without claiming that the latter report was authentic. -/

def timely (p : Person) (mincha : Nat) (started : Nat) := p=«rabbi-yochanan-b-napacha» ∧ mincha≤started

theorem firstPossibleCorrection (mincha : Nat) (started : Nat) (delay : Nat) : ¬timely «rabbi-yochanan-b-napacha» mincha started → (timely «rabbi-yochanan-b-napacha» mincha (started+delay) ↔ mincha-started≤delay) := by
  unfold timely at *
  grind

theorem eliminatingEarlyPreparation (mincha : Nat) (started : Nat) : started<mincha → timely «rabbi-yochanan-b-napacha» mincha (started+(mincha-started)) ∧ started+(mincha-started)=mincha := by
  unfold timely at *
  grind

end Talmud.LatePreparationReport
