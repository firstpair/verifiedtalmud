import VerifiedTalmud.Catalog

namespace Talmud.RoyalPrecedent
open Catalog

/- SOURCE: Jerusalem Sanhedrin 2:4:1.
MODELING: Judah argues from David following Abner’s bier. The reply
limits the precedent by an exceptional conciliatory purpose. Distinguish
a possible alternative justification from evidence of ordinary leave. -/

def precedent (king deceased : Person) (ordinary exceptional : Prop) :=
  king = «king-david» ∧ deceased = «abner» ∧ (ordinary ∨ exceptional)

def general (sage : Person) (ordinary : Prop) :=
  sage = «rabbi-yehudah-b-ilai» ∧ ordinary

theorem hiddenPremise (exceptional : Prop) :
    (∀ p, precedent «king-david» «abner» p exceptional →
      general «rabbi-yehudah-b-ilai» p) ↔ ¬ exceptional := by
  constructor
  · exact fun h e => (h False ⟨rfl,rfl,.inr e⟩).2
  · intro h p k
    exact ⟨rfl,k.2.2.resolve_right h⟩

theorem alternative :
    (∀ p, precedent «king-david» «abner» p True) ∧
      ¬ (∀ p, precedent «king-david» «abner» p True → general «rabbi-yehudah-b-ilai» p) := by
  exact ⟨fun _ => ⟨rfl,rfl,.inr trivial⟩,fun h => (hiddenPremise True).mp h trivial⟩

theorem exceptionDoesNotRefute :
    ∃ p, precedent «king-david» «abner» p True ∧ general «rabbi-yehudah-b-ilai» p := by
  exact ⟨True,⟨rfl,rfl,.inr trivial⟩,rfl,trivial⟩

theorem manyPrecedents {I : Type} (exceptional : I → Prop) :
    (∀ p, (∀ i, p ∨ exceptional i) → general «rabbi-yehudah-b-ilai» p) ↔
      ∃ i, ¬ exceptional i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    exact (h False (fun i => .inr (Classical.byContradiction fun n => e ⟨i,n⟩))).2
  · rintro ⟨i,hi⟩ p cases
    exact ⟨rfl,(cases i).resolve_right hi⟩

end Talmud.RoyalPrecedent
