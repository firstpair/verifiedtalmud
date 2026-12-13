import VerifiedTalmud.Catalog

namespace Talmud.PriestlyEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 2:7:1–2.
MODELING: Count qualified third-party witnesses under Yohanan’s distinction. A claimant’s own assertion adds zero. A peer’s testimony adds one. -/

def enough (p : Person) (strict : Prop) (n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (2≤n ∨ (¬strict ∧ 1≤n))

theorem gap (n : Nat) : enough «rabbi-yochanan-b-napacha» False n ∧ ¬enough «rabbi-yochanan-b-napacha» True n ↔ n=1 := by
  unfold enough at *
  grind

theorem peer (n : Nat) : enough «rabbi-yochanan-b-napacha» True (n+1) ↔ enough «rabbi-yochanan-b-napacha» False n := by
  unfold enough at *
  grind

end Talmud.PriestlyEvidence
