import VerifiedTalmud.Catalog

namespace Talmud.ShelterReturn
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 2:10:3.
MODELING: A return opportunity is a time at which reentry after an exit is feasible. Compare the two reported habits with a student’s ruling about compulsion. Model a possible return schedule as satisfying every duty, without any converse inference. -/

def practice (p : Person) (opportunity returns : Nat → Prop) :=
  (p = «rabban-gamliel» ∨ p = Person.eliezer) ∧
  ∀ t, opportunity t → returns t

def compliant (opportunity duty returns : Nat → Prop) :=
  ∀ t, opportunity t → duty t → returns t

theorem unidentifiable (o a b : Nat → Prop)
    (x : practice «rabban-gamliel» o a) (y : practice Person.eliezer o b) :
    ∀ duty, compliant o duty a ∧ compliant o duty b := by
  intro duty
  exact ⟨fun t ht _ => x.2 t ht,fun t ht _ => y.2 t ht⟩

theorem witness (o : Nat → Prop) (t : Nat) (ht : o t)
    (a : Nat → Prop) (x : practice Person.eliezer o a) :
    ∃ b, compliant o (fun _ => False) b ∧ ¬ compliant o (fun _ => True) b ∧ a t ∧ ¬ b t ∧
      (∀ j, j ≠ t → (a j ↔ b j)) := by
  refine ⟨fun j => a j ∧ j ≠ t,fun _ _ e => e.elim,?_,x.2 t ht,fun h => h.2 rfl,?_⟩
  · exact fun h => (h t ht trivial).2 rfl
  · exact fun j ne => ⟨fun h => ⟨h,ne⟩,fun h => h.1⟩

theorem forcesReturn (o d : Nat → Prop) :
    (∀ a, compliant o d a → practice «rabban-gamliel» o a) ↔
      ∀ t, o t → d t := by
  constructor
  · intro h
    exact (h d (fun _ _ k => k)).2
  · intro all a follows
    exact ⟨Or.inl rfl,fun t ht => follows t ht (all t ht)⟩

end Talmud.ShelterReturn
