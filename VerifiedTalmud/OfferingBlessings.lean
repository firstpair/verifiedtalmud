import VerifiedTalmud.Catalog

/-! Jerusalem Pesachim 10:7:1,5 and Pesachim 121a:4–6.
"covers x y" runs from the blessing recited to the obligation met.
Zeira's reverse inclusion is a question, not attributed to either tanna.
The arrow in the Bavli follows inclusion of rites. -/
namespace Talmud.OfferingBlessings
open Catalog

inductive Offering where
  | pesach | festival
  deriving DecidableEq
open Offering

def covers (p : Person) (x y : Offering) :=
  x = y ∨ (p = «rabbi-yishmael-b-elisha» ∧ x = pesach ∧ y = festival)

theorem change (x y : Offering) :
    (covers «rabbi-yishmael-b-elisha» x y ∧ ¬covers «rabbi-akiva» x y) ↔
    x = pesach ∧ y = festival := by
  have d : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  cases x <;> cases y <;> simp [covers,d]

def both (p : Person) (said : Offering → Prop) :=
  ∀ y, ∃ x, said x ∧ covers p x y

theorem minimum (said : Offering → Prop) :
    both «rabbi-yishmael-b-elisha» said ↔ said pesach := by
  constructor
  · intro h
    obtain ⟨x,hx,hc⟩ := h pesach
    simp [covers] at hc
    exact hc ▸ hx
  · intro h y
    cases y
    · exact ⟨_,h,.inl rfl⟩
    · exact ⟨_,h,.inr ⟨rfl,rfl,rfl⟩⟩

theorem independent (said : Offering → Prop) :
    both «rabbi-akiva» said ↔ said pesach ∧ said festival := by
  have d : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  simp [both,covers,d]
  exact ⟨fun h => ⟨h _,h _⟩,fun h x => by cases x; exact h.1; exact h.2⟩

theorem distinguishing_test (said : Offering → Prop) :
    (both «rabbi-yishmael-b-elisha» said ∧ ¬both «rabbi-akiva» said) ↔
      said pesach ∧ ¬said festival := by
  rw [minimum, independent]
  grind

def question (p : Person) (x y : Offering) :=
  x = y ∨ (p = «rav-zera» ∧ x = festival ∧ y = pesach)

theorem transpose (x y : Offering) :
    question «rav-zera» x y ↔ covers «rabbi-yishmael-b-elisha» y x := by
  cases x <;> cases y <;> simp [question,covers]

theorem common_core (x y : Offering) :
    (question «rav-zera» x y ∧ covers «rabbi-yishmael-b-elisha» x y) ↔
      covers «rabbi-akiva» x y := by
  have d : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  cases x <;> cases y <;> simp [covers,question,d]

theorem principal (main : Offering) :
    (∀ x y, (x = y ∨ x = main) ↔ covers «rabbi-yishmael-b-elisha» x y) ↔
      main = pesach := by
  constructor
  · intro h
    have := (h pesach festival).mpr (.inr ⟨rfl,rfl,rfl⟩)
    exact (this.resolve_left (by decide)).symm
  · rintro rfl x y
    cases x <;> cases y <;> simp [covers]

inductive Rite where
  | pour | sprinkle
  deriving DecidableEq
open Rite

def rite : Offering → Rite
  | pesach => pour
  | festival => sprinkle

def included (p : Person) (narrow broad : Rite) :=
  narrow = broad ∨ (p = «rabbi-yishmael-b-elisha» ∧ narrow = sprinkle ∧ broad = pour)

theorem by_rite (p : Person) (h : p = «rabbi-yishmael-b-elisha» ∨ p = «rabbi-akiva»)
    (x y : Offering) :
    covers p x y ↔ included p (rite y) (rite x) := by
  rcases h with rfl|rfl <;> cases x <;> cases y <;> simp [covers,included,rite]

theorem strict_inclusion (x y : Rite) :
    (included «rabbi-yishmael-b-elisha» x y ∧ ¬included «rabbi-akiva» x y) ↔
      x = sprinkle ∧ y = pour := by
  have d : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  cases x <;> cases y <;> simp [included,d]

end Talmud.OfferingBlessings
