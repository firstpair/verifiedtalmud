import VerifiedTalmud.Catalog

namespace Talmud.SecondBetrothalTerm
open Catalog

/- SOURCE: Kiddushin 59b:13–14.
MODELING: Test the first-clause attribution that provokes Hisda's question. Count completed days from the first proposal, allowing a later intervention before day thirty. Do not import the alternative attribution. -/

def lasting (p : Person) (elapsed : Nat) (intervention : Nat) := p=rav ∧ intervention<30 ∧ intervention≤elapsed

def temporary (p : Person) (elapsed : Nat) (intervention : Nat) := p=«shmuel-(amora)» ∧ intervention≤elapsed ∧ elapsed<30

theorem onsetOfDisagreement (elapsed : Nat) (intervention : Nat) : ¬(lasting rav elapsed intervention ↔ temporary «shmuel-(amora)» elapsed intervention) ↔ intervention<30 ∧ 30≤elapsed := by
  unfold lasting temporary at *
  grind

theorem timeToDivergence (elapsed : Nat) (wait : Nat) (intervention : Nat) : temporary «shmuel-(amora)» elapsed intervention → lasting rav (elapsed+wait) intervention ∧ (¬temporary «shmuel-(amora)» (elapsed+wait) intervention ↔ 30-elapsed≤wait) := by
  unfold lasting temporary at *
  grind

end Talmud.SecondBetrothalTerm
