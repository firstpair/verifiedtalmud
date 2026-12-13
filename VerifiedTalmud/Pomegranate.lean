import VerifiedTalmud.Catalog

/-! Chagigah 15b:6–11. MODELING: compare the two initial readings
on the question of eligibility to learn, not an obligation to study.
The pomegranate is a second argument about separating content from
conduct. We model neither the character of real people nor divine action. -/
namespace Talmud.Pomegranate
open Catalog

inductive Stage where
  | minor | adult
  deriving DecidableEq
open Stage

def reading (authority : Person) (exemplary : Prop) :=
  (authority = «rabbi-yochanan-b-napacha» ∧ exemplary) ∨
  authority = «rabbi-shimon-b-lakish»

def applies : Stage → Person
  | minor => «rabbi-yochanan-b-napacha»
  | adult => «rabbi-shimon-b-lakish»

def permits (s : Stage) (teacher : Person) (meets : Person → Prop) :=
  reading (applies s) (meets teacher)

theorem disagreement (q : Prop) :
    (reading «rabbi-shimon-b-lakish» q ∧ ¬ reading «rabbi-yochanan-b-napacha» q) ↔ ¬ q := by
  simp [reading, show «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» by decide]

theorem reconciliation (s : Stage) (p : Person) (q : Person → Prop) :
    permits s p q ↔ (q p ∨ s = adult) := by
  cases s <;> simp [permits, applies, reading,
    show «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» by decide]

theorem separating_case (q : Person → Prop) (s : Stage) (h : ¬ q «elisha-ben-abuya») :
    permits s «elisha-ben-abuya» q ↔ s = adult := by
  simp [reconciliation,h]

theorem identifiable (q : Person → Prop) :
    (∀ s t, (permits s «elisha-ben-abuya» q ↔ permits t «elisha-ben-abuya» q) → s = t) ↔
    ¬ q «elisha-ben-abuya» := by
  simp only [reconciliation]
  constructor
  · intro h hq
    have eq := h minor adult (by simp [hq])
    cases eq
  · intro h s t eq
    cases s <;> cases t <;> simp_all

def reconciles (choose : Stage → Person) :=
  ∀ s (q : Prop), reading (choose s) q ↔ q ∨ s = adult

theorem unique_reading (choose : Stage → Person) (h : reconciles choose) :
    choose minor = «rabbi-yochanan-b-napacha» ∧ choose adult = «rabbi-shimon-b-lakish» := by
  have a := h adult False
  have b := h minor False
  have c := h minor True
  simp [reading] at a b c
  exact ⟨c.resolve_right b,a⟩

inductive Part where
  | teaching | conduct
  deriving DecidableEq
open Part

def keep (learner source : Person) (part : Part) :=
  learner = «rabbi-meir» ∧ source = «elisha-ben-abuya» ∧ part = teaching

theorem separation (a b : Part) :
    (keep «rabbi-meir» «elisha-ben-abuya» a ∧ ¬ keep «rabbi-meir» «elisha-ben-abuya» b)
    ↔ a = teaching ∧ b = conduct := by
  cases a <;> cases b <;> simp [keep]

theorem no_blanket_filter :
    ¬ ∃ accept : Person → Prop, ∀ part,
      accept «elisha-ben-abuya» ↔ keep «rabbi-meir» «elisha-ben-abuya» part := by
  rintro ⟨_,h⟩
  have pair := (separation teaching conduct).mpr ⟨rfl,rfl⟩
  exact pair.2 ((h conduct).mp ((h teaching).mpr pair.1))

-- Record the parties and the change in the reported citation of Meir.
def reported (sage : Person → Prop) (speaker interlocutor cited : Person) (afterReply : Prop) :=
  speaker = «elijah» ∧ interlocutor = «rabba-bar-sheila» ∧ sage cited ∧
    (cited ≠ «rabbi-meir» ∨ afterReply)

theorem change (sage : Person → Prop) (p : Person) :
    (reported sage «elijah» «rabba-bar-sheila» p True ∧
    ¬ reported sage «elijah» «rabba-bar-sheila» p False) ↔ sage p ∧ p = «rabbi-meir» := by
  simp only [reported]
  grind

end Talmud.Pomegranate
