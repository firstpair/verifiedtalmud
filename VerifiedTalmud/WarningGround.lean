import VerifiedTalmud.Catalog
/-! Jerusalem Bikkurim 2:5:1–2. Represent the initial apparent
conflict and the two distinctions separately. One reading limits the denial
to karet. The final reading distinguishes the grounds of the warning. -/
namespace Talmud.WarningGround
open Catalog

inductive Ground where | blood | creature deriving DecidableEq
open Ground
def firstReport (p : Person) (lashes excision : Prop) := p = «rabbi-abba» ∧ lashes ∧ ¬excision
def finalReport (g : Ground) (lashes : Prop) := lashes ↔ g = creature
theorem compatible (g : Ground) :
    (∃ l k : Prop, firstReport «rabbi-abba» l k ∧ finalReport g l) ↔ g = creature := by
  constructor
  · rintro ⟨_,_,h,f⟩
    exact f.mp h.2.1
  · rintro rfl
    exact ⟨True,False,⟨rfl,trivial,id⟩,by simp [finalReport]⟩
theorem bloodOnly (l k : Prop) (h : firstReport «rabbi-abba» l k) : ¬finalReport blood l := by
  intro g
  cases g.mp h.2.1
theorem cannotCollapse : ¬∃ v : Prop, firstReport «rabbi-abba» v v := by
  rintro ⟨v,h⟩
  exact h.2.2 h.2.1

end Talmud.WarningGround
