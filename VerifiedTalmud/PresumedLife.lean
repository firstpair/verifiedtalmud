import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 28a:5–18 and 28b:1–3.
MODEL: Separate the question of age from the dispute about possible
future events. Model presumptions, never actual survival probabilities.
-/

namespace Talmud.PresumedLife
open Catalog

def original (teacher : Person) (age : Nat) : Prop :=
  teacher = «rava» ∧ age < 80

def evidence (objector : Person) (age : Nat) : Prop :=
  objector = «abaye» ∧ age = 100

theorem objection (a : Nat) (h : evidence «abaye» a) :
    ¬ original «rava» a ∧ a - 80 = 20 := by
  simp [original,evidence] at *
  omega

/-- Parameterize a possible exceptional tail, whose onset is unspecified. -/
def exception (speaker : Person) (start age : Nat) : Prop :=
  original speaker age ∨ start ≤ age

theorem twoConstraints (k : Nat) :
    (¬ exception «rava» k 80 ∧
      ∀ a, evidence «abaye» a → exception «rava» k a) ↔
    81 ≤ k ∧ k ≤ 100 := by
  simp [exception,original,evidence]
  omega

theorem middleUndetermined (a : Nat) (lo : 80 < a) (hi : a < 100) :
    ∃ x y, 81 ≤ x ∧ x ≤ 100 ∧ 81 ≤ y ∧ y ≤ 100 ∧
      exception «rava» x a ∧ ¬ exception «rava» y a := by
  refine ⟨a,a+1,?_⟩
  simp [exception,original]
  omega

theorem noMonotoneCutoff (p : Nat → Prop) (h : ∀ i j, i ≤ j → p j → p i)
    (agree : ∀ a, evidence «abaye» a → p a) : p 80 := by
  exact h 80 100 (by decide) (agree 100 ⟨rfl,rfl⟩)

/-- Death times measured in hours from delivery. Loss during the wife's
    life requires her still to be alive when the document takes effect. -/
def loss (husband wife time : Nat) : Prop :=
  time + 1 = husband ∧ time < wife

theorem lossCriterion (h w : Nat) (hh : 0 < h) :
    (∃ t, loss h w t) ↔ h ≤ w := by
  constructor
  · rintro ⟨t,he,hlt⟩
    omega
  · intro e
    exact ⟨h-1,by unfold loss; omega⟩

def challenge (speaker : Person) (husband wife : Nat) : Prop :=
  speaker = «rav-pappa» ∧ wife < husband ∧ ¬ ∃ t, loss husband wife t

theorem notCertain (w : Nat) :
    ∃ h, challenge «rav-pappa» h w ∧ ∀ h', challenge «rav-pappa» h' w → h ≤ h' := by
  refine ⟨w+1,⟨rfl,by omega,?_⟩,fun _ e => e.2.1⟩
  rw [lossCriterion _ _ (by omega)]
  omega

/-- Initial blanket concern about future events would give the same
    answer to the wineskin question regardless of the teacher. -/
abbrev wineConcern (teacher : Person) : Prop :=
  teacher = «rabbi-yehudah-b-ilai»

def uniform (asker respondent : Person) (prediction : Prop) : Prop :=
  asker = «rav-adda-b-matna» ∧ respondent = «rava» ∧
  (prediction ↔ wineConcern «rabbi-meir») ∧
  (prediction ↔ wineConcern «rabbi-yehudah-b-ilai»)

theorem noUniformAnswer (p : Prop) :
    ¬ uniform «rav-adda-b-matna» «rava» p := by
  intro h
  have e := h.2.2.1.mp (h.2.2.2.mpr rfl)
  exact (by decide : ¬ wineConcern «rabbi-meir») e

/-- A guard is sufficient only if dependable. No converse is assumed. -/
def guaranteed (critic : Person) (dependable : Prop) : Prop :=
  critic = «rav-mesharshiya» ∧ ∀ safe : Prop, (dependable → safe) → safe

theorem guarantor (p : Prop) :
    guaranteed «rav-mesharshiya» p ↔ p := by
  exact ⟨fun h => h.2 p id,fun h => ⟨rfl,fun _ e => e h⟩⟩

def concern (reader teacher : Person) (future : Bool) : Prop :=
  reader = «rava» ∧ future = true ∧ wineConcern teacher

theorem finalSeparation (f : Bool) :
    (concern «rava» «rabbi-meir» f ↔ concern «rava» «rabbi-yehudah-b-ilai» f) ↔
      f = false := by
  cases f <;> unfold concern <;> decide

end Talmud.PresumedLife
