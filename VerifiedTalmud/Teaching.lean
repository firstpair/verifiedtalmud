import VerifiedTalmud.Catalog

/-!
Eruvin 54b:11–17. Count each lesson heard by a learner, excluding a
group's own teaching. Aaron's sons enter and teach as one cohort.
The seating dispute does not affect attendance. Recitation counts
and mastery of the material are kept distinct.
-/
namespace Talmud.Teaching
open Catalog

inductive Audience where
  | individual (p : Person) | elders | people
  deriving DecidableEq
open Audience

structure Lesson where
  instructors : List Person
  listeners : List Audience
  deriving DecidableEq

def sons := [individual elazar, individual itamar]
def late := [elders, people]
def first := individual aaron

/-- The final, unnamed instructors are the elders. -/
def sequence : List Lesson :=
  [⟨[moses],[first]⟩,
   ⟨[moses],first :: sons⟩,
   ⟨[moses],first :: sons ++ [elders]⟩,
   ⟨[moses],first :: sons ++ late⟩,
   ⟨[aaron],sons ++ late⟩,
   ⟨[elazar,itamar],late⟩,
   ⟨[],[people]⟩]

def heard (a : Audience) (lessons : List Lesson) :=
  (lessons.filter fun l => a ∈ l.listeners).length

def taughtBy (p : Person) := sequence.filter fun l => p ∈ l.instructors

theorem direct_counts :
    (first :: sons ++ late).map (fun a => heard a (taughtBy moses)) =
      [4,3,3,2,1] := by decide

theorem common_result (a : Audience)
    (h : a ∈ [individual aaron,individual elazar,individual itamar,elders,people]) :
    heard a sequence = 4 := by
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem joint_instruction :
    taughtBy elazar = taughtBy itamar ∧
    heard people (taughtBy elazar ++ taughtBy itamar) ≠
      heard people (sequence.filter (fun l => elazar ∈ l.instructors || itamar ∈ l.instructors)) := by
  decide

theorem distinct_teachers (p : Person) (h : p = elazar ∨ p = itamar) :
    heard (individual p) (taughtBy moses) = 3 ∧
    heard (individual p) (taughtBy aaron) = 1 ∧
    heard (individual p) (taughtBy p) = 0 := by
  rcases h with rfl | rfl <;> decide

theorem every_session_needed (l : Lesson) (ls rs : List Lesson)
    (h : sequence = ls ++ l :: rs) : ∃ a, heard a (ls ++ rs) < 4 := by
  have hm : l ∈ sequence := by rw [h]; simp
  have witness : ∃ a, a ∈ l.listeners ∧ heard a sequence = 4 := by
    by_cases hl : individual aaron ∈ l.listeners
    · exact ⟨individual aaron,hl,by decide⟩
    have hp : people ∈ l.listeners := by
      simp [sequence] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [late,first] at *
    exact ⟨people,hp,by decide⟩
  obtain ⟨a,ha,h4⟩ := witness
  rw [h] at h4
  simp [heard,ha] at h4 ⊢
  exact ⟨a,by omega⟩

/- MODELING: For n cohorts entering one by one and hearing all subsequent
   lessons, the zero-based entry index gives the later reviews required. -/
theorem unique_reviews (n i reviews : Nat) (h : i < n) :
    n - i + reviews = n ↔ reviews = i := by omega

theorem direct_and_shared (n i : Nat) (h : i < n) :
    0 < n - i ∧ (n - i) + i = n := by omega

def relay : List Lesson :=
  [⟨[moses],[first]⟩, ⟨[aaron],sons⟩, ⟨[elazar,itamar],[elders]⟩, ⟨[],[people]⟩]

theorem relay_excludes_moses (p : Person) (h : p = elazar ∨ p = itamar) :
    (∀ l ∈ relay, moses ∈ l.instructors → individual p ∉ l.listeners) ∧
    heard (individual p) (taughtBy moses) > 0 := by
  rcases h with rfl | rfl <;> simp [relay,first] <;> decide

theorem single_teacher (lessons : List Lesson)
    (only : ∀ l ∈ lessons, l.instructors = [moses]) :
    ∀ l ∈ lessons, aaron ∉ l.instructors ∧ elazar ∉ l.instructors ∧ itamar ∉ l.instructors := by
  intro l member
  rw [only l member]
  decide

/- The episode attests a failure after four hundred repetitions. It does
   not establish a universal relation between a number and mastery. -/
def firstAttempt (teacher : Person) (repetitions : Nat) (learned : Bool) :=
  teacher = «rabbi-perida» ∧ repetitions = 400 ∧ learned = false

def meets (t : Person) (n : Nat) (learned : Bool) :=
  (t = Person.eliezer ∧ n ≥ 4) ∨ (t = Person.akiva ∧ learned = true)

theorem count_without_mastery (n : Nat) (learned : Bool)
    (h : firstAttempt «rabbi-perida» n learned) :
    meets Person.eliezer n learned ∧ ¬ meets Person.akiva n learned := by
  obtain ⟨_,rfl,rfl⟩ := h
  unfold meets; decide
end Talmud.Teaching
