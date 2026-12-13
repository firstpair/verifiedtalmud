import VerifiedTalmud.Catalog

namespace Talmud.FlourShortage
open Catalog

/- SOURCE: Menachot 9b:10–14.
MODELING: Model the two shortage stages as separate hypothetical cases. The distinction between burning and eating is essential. Malkiyu’s challenge is a proposed inference that the next answer contests. -/

structure Outcomes where
  deficientWithoutRepair : Prop
  refill : Prop
  proceed : Prop
  eat : Prop

def challenge (who : Person) (o : Outcomes) :=
  who = «rav-malkiyu» ∧ ¬ o.refill ∧ ¬ o.proceed
def reply (o : Outcomes) := o.refill ∧ o.proceed ∧ ¬ o.eat ∧ o.deficientWithoutRepair
def twoRestrictions (o : Outcomes) :=
  o.deficientWithoutRepair ∧ (¬ o.proceed ∨ ¬ o.eat)

theorem rival {o} (h : reply o) :
    ¬ challenge «rav-malkiyu» o ∧ ¬ (o.proceed → o.eat) := by
  exact ⟨fun k => k.2.1 h.1,fun e => h.2.2.1 (e h.2.1)⟩

theorem missingAssumptions (o : Outcomes) (restricted : twoRestrictions o) :
    challenge «rav-malkiyu» o ↔
      ((o.deficientWithoutRepair → ¬ o.refill) ∧ (o.proceed → o.eat)) := by
  constructor
  · intro h
    exact ⟨fun _ => h.2.1, fun p => False.elim (h.2.2 p)⟩
  · rintro ⟨early,late⟩
    refine ⟨rfl,early restricted.1,?_⟩
    intro can
    exact (restricted.2.resolve_left (fun blocked => blocked can)) (late can)

theorem weakerReading :
    ∃ o, twoRestrictions o ∧ ¬ challenge «rav-malkiyu» o ∧ reply o := by
  let o : Outcomes := ⟨True,True,True,False⟩
  have r : reply o := ⟨trivial,trivial,id,trivial⟩
  exact ⟨o,⟨r.2.2.2,Or.inr r.2.2.1⟩,(rival r).1,r⟩

end Talmud.FlourShortage
