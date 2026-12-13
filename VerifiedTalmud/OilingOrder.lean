import VerifiedTalmud.Catalog

namespace Talmud.OilingOrder
open Catalog

/- SOURCE: Jerusalem Orlah 2:7:1–4.
MODELING: Analyze an ordered pair of applications. Compare the endpoint
tests as functions, then spell out the premises of the inference
from the broad bowl to the same-side case. -/

inductive Status where | pure | impure deriving DecidableEq

def first (p : Person) (x y z : Status) :=
  p = Person.eliezer ∧ z = x ∧ x ≠ y

theorem incompatible (x y : Status) :
    ¬ ∃ z, first Person.eliezer x y z ∧ z = y := by
  rintro ⟨z,⟨_,rfl,h⟩,e⟩
  exact h e

theorem unorderedFails :
    ¬ ∃ rule : Status → Status → Status, (∀ x y, rule x y = rule y x) ∧
      ∀ x y, x ≠ y → first Person.eliezer x y (rule x y) := by
  rintro ⟨f,h,k⟩
  have a := (k .pure .impure (by decide)).2.1
  have b := (k .impure .pure (by decide)).2.1
  rw [h] at a
  exact Status.noConfusion (a.symm.trans b)

def analogy (teacher a b : Person) (vessel oil : Prop) :=
  teacher = «rabbi-yochanan-b-napacha» ∧ a = «rabbi-yehudah-b-ilai» ∧
    b = Person.eliezer ∧ (vessel → oil)

def broad (reporter : Person) (bowl vessel : Prop) :=
  reporter = «rabbi-abahu» ∧ (bowl → vessel)

theorem transfer (bowl oil : Prop) :
    (∀ v, broad «rabbi-abahu» bowl v →
      analogy «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» Person.eliezer v oil →
      oil) ↔ bowl ∨ oil := by
  constructor
  · intro h
    by_cases a : bowl
    · exact .inl a
    · exact .inr (h False ⟨rfl,a⟩ ⟨rfl,rfl,rfl,False.elim⟩)
  · rintro (b|o) v c k
    · exact k.2.2.2 (c.2 b)
    · exact o

theorem needsExtension :
    ¬ ∀ narrow v oil : Prop, narrow →
      analogy «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» Person.eliezer v oil →
      oil := by
  exact fun h => h True False False trivial ⟨rfl,rfl,rfl,id⟩

end Talmud.OilingOrder
