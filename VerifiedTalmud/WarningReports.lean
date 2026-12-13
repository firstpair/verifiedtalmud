import VerifiedTalmud.Catalog

namespace Talmud.WarningReports
open Catalog
set_option autoImplicit false

def proceed (p : Person) (s : Prop) (w n : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((s ∨ 0<w) ∧ 2≤n)

theorem self (s : Prop) (n : Nat) : (proceed «rabbi-eliezer-b-hyrcanus» s 0 n ∧ ¬proceed «rabbi-eliezer-b-hyrcanus» False 0 n) ↔ s ∧ 2≤n := by
  unfold proceed at *
  grind

theorem distinction (w n : Nat) (h : 0<w) : (proceed «rabbi-eliezer-b-hyrcanus» False w n ↔ proceed «rabbi-eliezer-b-hyrcanus» True 0 n) ∧ (¬proceed «rabbi-eliezer-b-hyrcanus» True w n ↔ n<2) := by
  unfold proceed at *
  grind

end Talmud.WarningReports
