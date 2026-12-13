import VerifiedTalmud.Catalog

namespace Talmud.RomanDiadem
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 4:1:6.
MODELING: For one inscription number rows from the top starting at one. Test the vertically ordered description against Eleazar’s observation at Rome. -/

def observed (p : Person) (holy : Nat) (nameRow : Nat) (lines : Nat) := p=«rabbi-elazar-b-yose» ∧ lines=1 ∧ 1≤holy ∧ holy≤lines ∧ 1≤nameRow ∧ nameRow≤lines

def ordered (holy : Nat) (nameRow : Nat) := nameRow<holy

theorem singleRowConflict (holy : Nat) (nameRow : Nat) (lines : Nat) : observed «rabbi-elazar-b-yose» holy nameRow lines → ¬ordered holy nameRow := by
  unfold observed ordered at *
  grind

theorem minimalRepair (holy : Nat) (nameRow : Nat) (lines : Nat) : observed «rabbi-elazar-b-yose» holy nameRow lines → ∀ capacity : Nat, (holy+1≤capacity ↔ 2≤capacity) := by
  unfold observed at *
  grind

end Talmud.RomanDiadem
