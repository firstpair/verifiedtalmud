import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 6:8:8. Jonah reconciles Samuel and Eleazar with two scenarios.
MODEL: distinguish seller separation from order of receipt per notes
199–204. Silence about the other cases is not a contrary ruling.
-/
namespace Talmud.DivisionOrder
open Catalog

def attested (teacher : Person) (separated last : Prop) :=
  teacher = «rabbi-yonah» ∧ ((separated ∧ ¬last) ∨ (¬separated ∧ last))

def consistent (view : Person) (p : Prop → Prop → Prop) :=
  ∀ a b, attested view a b → p a b

theorem forcedCases (a b : Prop) :
    (∀ p, consistent «rabbi-yonah» p → p a b) ↔ ¬(a ↔ b) := by
  constructor
  · intro h
    have e := h (attested «rabbi-yonah») (fun _ _ x => x)
    unfold attested at e
    grind
  · intro h p c
    exact c a b ⟨rfl,by grind⟩

theorem remaining (a b : Prop) :
    (∃ p, consistent «rabbi-yonah» p ∧ ¬p a b) ↔ (a ↔ b) := by
  constructor
  · rintro ⟨p,c,n⟩
    by_cases e : a ↔ b
    · exact e
    · exact (n ((forcedCases _ _).mpr e p c)).elim
  · intro h
    exact ⟨attested «rabbi-yonah»,fun _ _ x => x,fun e => by unfold attested at e; grind⟩

theorem twoExtensions :
    ∃ p q, consistent «rabbi-yonah» p ∧ consistent «rabbi-yonah» q ∧
      p True True ∧ ¬q True True ∧ ¬p False False ∧ q False False := by
  refine ⟨fun a b => a ∨ b, fun a b => ¬a ∨ ¬b, ?_⟩
  unfold consistent attested
  grind

end Talmud.DivisionOrder
