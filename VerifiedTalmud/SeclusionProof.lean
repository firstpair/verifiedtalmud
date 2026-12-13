import VerifiedTalmud.Catalog

namespace Talmud.SeclusionProof
open Catalog
set_option autoImplicit false

def enough (p : Person) (w s : Nat) := 2≤w ∧ ((p=«rabbi-yehoshua-b-hananyah» ∧ 2≤s) ∨ (p=«rabbi-eliezer-b-hyrcanus» ∧ 1≤s))

theorem difference (w s : Nat) : enough «rabbi-eliezer-b-hyrcanus» w s ∧ ¬enough «rabbi-yehoshua-b-hananyah» w s ↔ 2≤w ∧ s=1 := by
  have distinct : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold enough at *
  grind

theorem addition (w s : Nat) (x : enough «rabbi-eliezer-b-hyrcanus» w s) : enough «rabbi-yehoshua-b-hananyah» w (s+1) ∧ (enough «rabbi-yehoshua-b-hananyah» w s ↔ 2≤s) := by
  have distinct : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold enough at *
  grind

end Talmud.SeclusionProof
