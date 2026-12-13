import VerifiedTalmud.Catalog

namespace Talmud.RestorationCounterexample
open Catalog

/- SOURCE: Berakhot 28a:6–8.
MODELING: Test Gamliel’s appeal to the return of Ammon against Joshua’s counterexample about Israel, separating the particular claim from a uniform interpretive rule. -/

def claim (p : Person) (promised : Prop) (returned : Prop) := p=«rabban-gamliel» ∧ promised ∧ returned

def response (p : Person) (israelPromised : Prop) (israelReturned : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ israelPromised ∧ ¬israelReturned

def uniform (promised : Prop) (returned : Prop) (israelPromised : Prop) (israelReturned : Prop) := (promised → returned) ∧ (israelPromised → israelReturned)

theorem invalidGeneralization (promised : Prop) (returned : Prop) (israelPromised : Prop) (israelReturned : Prop) : response «rabbi-yehoshua-b-hananyah» israelPromised israelReturned → ¬uniform promised returned israelPromised israelReturned := by
  unfold response uniform at *
  grind

theorem particularStillOpen (israelPromised : Prop) (israelReturned : Prop) : response «rabbi-yehoshua-b-hananyah» israelPromised israelReturned → claim «rabban-gamliel» True True ∧ ¬uniform True True israelPromised israelReturned := by
  unfold claim response uniform at *
  grind

end Talmud.RestorationCounterexample
