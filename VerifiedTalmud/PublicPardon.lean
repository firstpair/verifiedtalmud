import VerifiedTalmud.Catalog

namespace Talmud.PublicPardon
open Catalog

/- SOURCE: Sanhedrin 107b:2–4.
MODELING: Compare private forgiveness in David’s lifetime with its public manifestation in Solomon’s. Use ordered events without assigning historical dates. -/

def promise (p : Person) (pardon : Nat) (death : Nat) (sign : Nat) := p=«king-david» ∧ pardon<death ∧ death<sign

def fulfilment (p : Person) (sign : Nat) (sonEnd : Nat) := p=«king-solomon» ∧ sign<sonEnd

theorem temporalSeparation (pardon : Nat) (death : Nat) (sign : Nat) (sonEnd : Nat) : promise «king-david» pardon death sign → fulfilment «king-solomon» sign sonEnd → pardon+2≤sign ∧ pardon+3≤sonEnd := by
  unfold promise fulfilment at *
  grind

theorem lastOpportunity (pardon : Nat) (death : Nat) (sign : Nat) (sonEnd : Nat) : promise «king-david» pardon death sign → fulfilment «king-solomon» sign sonEnd → sonEnd=death+2 → sign=death+1 := by
  unfold promise fulfilment at *
  grind

end Talmud.PublicPardon
