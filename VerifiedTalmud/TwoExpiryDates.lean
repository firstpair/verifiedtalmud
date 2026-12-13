import VerifiedTalmud.Catalog

namespace Talmud.TwoExpiryDates
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 9:6:9.
MODELING: Compare Hisda’s age crossing with Hila’s report of Yohanan on a passed propitiation deadline. Use open intervals and evaluate before the second date. -/

def age (p : Person) (first : Nat) (second : Nat) (birthday : Nat) := p=«rav-chisda» ∧ first<birthday ∧ birthday<second

def time (p : Person) (second : Nat) (deadline : Nat) := p=«rabbi-yochanan-b-napacha» ∧ deadline<second

theorem earlierDeadline (first : Nat) (second : Nat) (birthday : Nat) (deadline : Nat) : age «rav-chisda» first second birthday → deadline≤birthday → time «rabbi-yochanan-b-napacha» second deadline := by
  unfold age time at *
  grind

theorem differenceCase (first : Nat) (second : Nat) (birthday : Nat) (deadline : Nat) : first<birthday → (time «rabbi-yochanan-b-napacha» second deadline ∧ ¬age «rav-chisda» first second birthday ↔ deadline<second ∧ second≤birthday) := by
  unfold age time at *
  grind

end Talmud.TwoExpiryDates
