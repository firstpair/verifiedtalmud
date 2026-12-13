import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryAndSacredUses
open Catalog

/- SOURCE: Menachot 5b:24.
MODELING: Model Adda bar Abba's proposed mixed-kind counterexample to inferring the second prohibition solely from the first. -/

def instanceCase (p : Person) (ordinary : Prop) (sacred : Prop) := p=«rav-adda-b-abba» ∧ ¬ordinary ∧ sacred

def forward (ordinary : Prop) (sacred : Prop) := ¬ordinary → ¬sacred

def reverse (ordinary : Prop) (sacred : Prop) := ¬sacred → ¬ordinary

theorem directionalObjection (ordinary : Prop) (sacred : Prop) : instanceCase «rav-adda-b-abba» ordinary sacred → ¬forward ordinary sacred ∧ ¬(sacred → ordinary) ∧ reverse ordinary sacred := by
  unfold instanceCase forward reverse at *
  grind

theorem scopeOfARepair (ordinary : Prop) (sacred : Prop) : instanceCase «rav-adda-b-abba» ordinary sacred → ∀ guard : Prop, ((guard ∧ ¬ordinary → ¬sacred) ↔ ¬guard) := by
  unfold instanceCase at *
  grind

end Talmud.OrdinaryAndSacredUses
