import VerifiedTalmud.Catalog

namespace Talmud.NestDependence
open Catalog
set_option autoImplicit false

/-! An inference about broken branches needs both an attribution
of the material and identification of the object taken. -/
structure Reading where
  localBranches : Prop
  nestItself : Prop

def offered (p : Person) (r : Reading) :=
  (p = «rabbi-shimon-b-lakish» ∧ r.localBranches ∧ r.nestItself) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ ¬r.localBranches ∧ ¬r.nestItself)

def informative (r : Reading) :=
  ∀ permitted : Prop, (r.localBranches → r.nestItself → permitted) → permitted

theorem both_required (r : Reading) :
    informative r ↔ r.localBranches ∧ r.nestItself := by
  constructor
  · intro h
    exact h _ (fun a b => And.intro a b)
  · rintro ⟨a,b⟩ _ k
    exact k a b

theorem separates (p : Person) (r : Reading) (k : offered p r) :
    informative r ↔ p = «rabbi-shimon-b-lakish» := by
  rw [both_required]
  have : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold offered at k
  grind

theorem response (r : Reading) (k : offered «rabbi-yochanan-b-napacha» r) :
    ¬informative { r with localBranches := True } ∧
      ¬informative { r with nestItself := True } := by
  simp [offered,show «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» by decide] at k
  simp [both_required,k.1,k.2]

inductive Occupant where | egg | dependent | independent
def permitted : Occupant → Prop
  | .independent => True
  | _ => False
def hatched : Occupant → Prop
  | .egg => False
  | _ => True

theorem hatching_insufficient :
    ¬∃ rule : Prop → Prop, ∀ c, rule (hatched c) ↔ permitted c := by
  rintro ⟨f,h⟩
  exact (h .dependent).mp ((h .independent).mpr trivial)

end Talmud.NestDependence
