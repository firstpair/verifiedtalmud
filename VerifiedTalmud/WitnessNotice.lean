import VerifiedTalmud.Catalog

namespace Talmud.WitnessNotice
open Catalog

/- SOURCE: Yevamot 113b:13–15.
MODELING: Hold proper delivery and prior identification to witnesses fixed. Rava uses Gudgada’s testimony to dispense with awareness and reasons that cancellation would have been communicated to the witnesses. Model this last inference as one-way. The witness slot indicates the precedent invoked to waive awareness, with any other value meaning this precedent is absent. -/

def consistent (p : Person) (informed canceled : Prop) :=
  p = rava ∧ (canceled → informed)
def effective (witness : Person) (aware canceled : Prop) :=
  (aware ∨ witness = «rabbi-yohanan-b-gudgada») ∧ ¬canceled

theorem secure (w : Person) (n a : Prop) :
    (∀ c, consistent rava n c → effective w a c) ↔
    (a ∨ w = «rabbi-yohanan-b-gudgada») ∧ ¬n := by
  constructor
  · intro h
    have t := h True
    have f := h False
    unfold consistent effective at *
    grind
  · unfold consistent effective
    grind

theorem ignorance (n : Prop) :
    (∀ c, consistent rava n c → effective «rabbi-yohanan-b-gudgada» False c) ↔ ¬n := by
  rw [secure]
  simp

theorem countercase (a : Prop) :
    ∃ c d, consistent rava True c ∧ consistent rava True d ∧
      effective «rabbi-yohanan-b-gudgada» a c ∧ ¬effective «rabbi-yohanan-b-gudgada» a d := by
  exact ⟨False,True,by simp [consistent,effective]⟩

end Talmud.WitnessNotice
