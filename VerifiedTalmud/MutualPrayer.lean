import VerifiedTalmud.Catalog

namespace Talmud.MutualPrayer
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:2:3.
MODELING: Isolate the four reciprocal clauses reported by Pedat. Hold other petitions fixed and model Hiyya bar Abba's added petitions by one conjunction. Compare the desiderata only. A prayer is not a claim about actual conduct. -/

def reciprocal (p : Person) (hateIn : Prop) (hateOut : Prop) (envyIn : Prop) (envyOut : Prop) := p=«rabbi-pedat» ∧ ¬hateIn ∧ ¬hateOut ∧ ¬envyIn ∧ ¬envyOut

def extended (p : Person) (hateIn : Prop) (hateOut : Prop) (envyIn : Prop) (envyOut : Prop) (addition : Prop) := p=«rabbi-chiyya-b-abba» ∧ ¬hateIn ∧ ¬hateOut ∧ ¬envyIn ∧ ¬envyOut ∧ addition

theorem oneDirectionIsInsufficient (hateIn : Prop) (hateOut : Prop) (envyIn : Prop) (envyOut : Prop) : ¬hateOut → ¬envyOut → (¬reciprocal «rabbi-pedat» hateIn hateOut envyIn envyOut ↔ hateIn ∨ envyIn) := by
  unfold reciprocal at *
  grind

theorem extensionUnderReversal (hateIn : Prop) (hateOut : Prop) (envyIn : Prop) (envyOut : Prop) (addition : Prop) : extended «rabbi-chiyya-b-abba» hateOut hateIn envyOut envyIn addition ↔ reciprocal «rabbi-pedat» hateIn hateOut envyIn envyOut ∧ addition := by
  unfold reciprocal extended at *
  grind

end Talmud.MutualPrayer
