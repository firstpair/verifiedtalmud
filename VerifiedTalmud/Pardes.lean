import VerifiedTalmud.Catalog

/-! Chagigah 14b:8–9, Jerusalem Chagigah 2:1:9.
SOURCE: the two named lists reverse the assignments of the first
two outcomes. MODELING: compare the exit only for Akiva. Do not add
a description of his entrance to the Bavli. -/
namespace Talmud.Pardes
open Catalog

inductive Witness where
  | bavli | yerushalmi
  deriving DecidableEq
inductive Outcome where
  | died | hurt | saplings | peace
  deriving DecidableEq
open Witness Outcome

def subject : Witness → Outcome → Person
  | bavli, died | yerushalmi, hurt => «shimon-b-azzai»
  | bavli, hurt | yerushalmi, died => «shimon-b-zoma»
  | _, saplings => «elisha-ben-abuya»
  | _, peace => «rabbi-akiva»

def exchange : Outcome → Outcome
  | died => hurt
  | hurt => died
  | x => x

theorem recover (w : Witness) (x y : Outcome) :
    subject w x = subject w y ↔ x = y := by
  cases w <;> cases x <;> cases y <;> decide

theorem match_across (x y : Outcome) :
    subject bavli x = subject yerushalmi y ↔ exchange x = y := by
  cases x <;> cases y <;> decide

theorem roster (w : Witness) (p : Person) :
    (∃ x, subject w x = p) ↔
      p = «shimon-b-azzai» ∨ p = «shimon-b-zoma» ∨ p = «elisha-ben-abuya» ∨ p = «rabbi-akiva» := by
  constructor
  · rintro ⟨x,rfl⟩
    cases w <;> cases x <;> decide
  · rintro (rfl|rfl|rfl|rfl) <;> cases w <;>
      first | exact ⟨died,rfl⟩ | exact ⟨hurt,rfl⟩ | exact ⟨saplings,rfl⟩ | exact ⟨peace,rfl⟩

theorem same_outcome (p : Person) :
    (∃ x, subject bavli x = p ∧ subject yerushalmi x = p) ↔
    p = «elisha-ben-abuya» ∨ p = «rabbi-akiva» := by
  constructor
  · rintro ⟨x,rfl,h⟩
    have e := (match_across x x).mp h.symm
    cases x <;> simp [exchange] at e <;> decide
  · rintro (rfl|rfl)
    · exact ⟨saplings,rfl,rfl⟩
    · exact ⟨peace,rfl,rfl⟩

theorem distinct_outcomes (p : Person) :
    (∃ x y, subject bavli x = p ∧ subject yerushalmi y = p ∧ x ≠ y) ↔
    p = «shimon-b-azzai» ∨ p = «shimon-b-zoma» := by
  constructor
  · rintro ⟨x,y,rfl,h,n⟩
    rw [← (match_across x y).mp h.symm] at n
    cases x <;> simp [exchange] at n <;> decide
  · rintro (rfl|rfl)
    · exact ⟨died,hurt,rfl,rfl,by decide⟩
    · exact ⟨hurt,died,rfl,rfl,by decide⟩

theorem identify_version (w : Witness) :
    (subject w died = «shimon-b-azzai» ↔ w = bavli) ∧
    (subject w died = «shimon-b-zoma» ↔ w = yerushalmi) := by
  cases w <;> decide

theorem incompatible (f : Outcome → Person)
    (a : f died = «shimon-b-azzai») (b : f died = «shimon-b-zoma») : False :=
  (by decide : «shimon-b-azzai» ≠ «shimon-b-zoma») (a.symm.trans b)

-- Which distinctions can a single list preserve?
theorem common_classification {α : Type} (classify : Outcome → α) :
    (∃ f : Person → α, ∀ w x, f (subject w x) = classify x) ↔
    classify died = classify hurt := by
  constructor
  · rintro ⟨f,h⟩
    exact (h bavli died).symm.trans (h yerushalmi hurt)
  · intro eq
    refine ⟨fun p => if p = «rabbi-akiva» then classify peace else
      if p = «elisha-ben-abuya» then classify saplings else classify died, ?_⟩
    intro w x
    cases w <;> cases x <;> first | exact eq | rfl

end Talmud.Pardes
