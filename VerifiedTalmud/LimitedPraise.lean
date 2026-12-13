import VerifiedTalmud.Catalog

namespace Talmud.LimitedPraise
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 1:8:10.
MODELING: Formalize the two limiting phrases at the beginning. Beauty and height mark the cited distinctions. Other is an arbitrary additional excellence. Distinguish a limited reading from attributing comprehensive superiority. -/

def absalomCase (p : Person) (beauty : Prop) := p=«absalom» ∧ beauty

def saulCase (p : Person) (height : Prop) := p=«king-saul» ∧ height

def generalized (beauty : Prop) (height : Prop) (other : Prop) := (beauty ∨ height) → other

theorem limitsOnInference (beauty : Prop) (height : Prop) (other : Prop) : absalomCase «absalom» beauty → saulCase «king-saul» height → (¬generalized beauty height other ↔ ¬other) := by
  unfold absalomCase saulCase generalized at *
  grind

theorem evidenceLeavesFurtherExcellenceUndecided (beauty : Prop) (height : Prop) : absalomCase «absalom» beauty → saulCase «king-saul» height → (∃ further : Prop, generalized beauty height further) ∧ (∃ further : Prop, ¬generalized beauty height further) := by
  unfold absalomCase saulCase generalized
  intro h g
  exact ⟨⟨True,by grind⟩,⟨False,by grind⟩⟩

end Talmud.LimitedPraise
