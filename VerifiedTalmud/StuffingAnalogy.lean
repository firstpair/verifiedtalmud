import VerifiedTalmud.Catalog

namespace Talmud.StuffingAnalogy
open Catalog

/- SOURCE: Pesachim 74a:9–10.
MODELING: Represent Rabba's answer as equal absorption and release. Test whether a favorable ruling in the cited case needs that equality when the alternative outlet suffices. -/

def balance (p : Person) (absorbed : Nat) (released : Nat) := p=«rabbah-b-nachmani» ∧ absorbed=released

def sufficient (absorbed : Nat) (released : Nat) (outlet : Prop) := outlet ∨ released=absorbed

theorem alternativeExplanation (absorbed : Nat) (released : Nat) (outlet : Prop) : sufficient absorbed released outlet ∧ ¬balance «rabbah-b-nachmani» absorbed released ↔ outlet ∧ absorbed≠released := by
  unfold balance sufficient at *
  grind

theorem quantitativeCounterexample (absorbed : Nat) (released : Nat) (outlet : Prop) : outlet → released<absorbed → sufficient absorbed released outlet ∧ ¬balance «rabbah-b-nachmani» absorbed released ∧ 0<absorbed-released := by
  unfold balance sufficient at *
  grind

end Talmud.StuffingAnalogy
