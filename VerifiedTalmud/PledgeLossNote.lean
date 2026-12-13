import VerifiedTalmud.Catalog

namespace Talmud.PledgeLossNote
open Catalog
set_option autoImplicit false

def recovery (p : Person) (d : Prop) (n r : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((d → r=0) ∧ (¬d → r=n)) ∨ p=«rabbi-akiva» ∧ r=0

theorem ordinary (n r : Nat) (h : 0<n) (x : recovery «rabbi-eliezer-b-hyrcanus» False n r) : ¬recovery «rabbi-akiva» False n r ∧ r>0 := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold recovery at *
  grind

theorem document (d : Prop) (r : Nat) : (recovery «rabbi-akiva» d 1000 r ∧ recovery «rabbi-eliezer-b-hyrcanus» d 1000 r) ↔ d ∧ r=0 := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold recovery at *
  grind

end Talmud.PledgeLossNote
