import VerifiedTalmud.Catalog

namespace Talmud.BindingWindow
open Catalog

/- SOURCE: Menachot 35b:10.
MODELING: Abaye and Rava locate the blessing between placing and binding the tefillin. Use integral time ticks. Include placement and require strict precedence to completion at binding, as in Shmuel's general requirement. Leave the alternative transmission chains distinct. -/

def window (p : Person) (placement : Nat) (blessing : Nat) (binding : Nat) := (p=abaye ∨ p=rava) ∧ placement≤blessing ∧ blessing<binding

def prior (p : Person) (blessing : Nat) (binding : Nat) := p=«shmuel-(amora)» ∧ blessing<binding

theorem possibleReconciliation (placement : Nat) (binding : Nat) : (∃ t : Nat, window abaye placement t binding ∧ prior «shmuel-(amora)» t binding) ↔ placement<binding := by
  unfold window prior
  constructor
  · grind
  · intro h
    exact ⟨placement,by grind⟩

theorem whenPlacementIsForced (placement : Nat) (binding : Nat) : placement<binding → ((∀ t : Nat, window rava placement t binding → t=placement) ↔ binding=placement+1) := by
  unfold window
  intro h
  constructor
  · intro a
    by_cases h2 : placement+1<binding
    · have := a (placement+1) (by grind)
      grind
    · grind
  · grind

end Talmud.BindingWindow
