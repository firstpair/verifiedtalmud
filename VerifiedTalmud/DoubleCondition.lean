import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 61a:9–11 and 61b:1–12.
MODELING: The positive promise is fixed. The model varies the failure clause,
tracking what the wording guarantees, not the legal allocation if it is absent.
The last examples formalize possible readings considered by the Gemara.
-/

namespace Talmud.DoubleCondition
open Catalog

inductive Wording where
  | positiveOnly | amongYou | explicitCanaan
  deriving DecidableEq

abbrev effective (sage : Person) (words : Wording) : Prop :=
  (sage = «rabbi-meir» ∧ words ≠ .positiveOnly) ∨
  sage = «rabbi-hanina-b-gamliel»

/-- A guarantee for Canaan if the tribes do not cross. -/
abbrev canaan (sage : Person) (words : Wording) : Prop :=
  (sage = «rabbi-meir» ∧ words ≠ .positiveOnly) ∨
  (sage = «rabbi-hanina-b-gamliel» ∧ words = .explicitCanaan)

theorem separateTests (w : Wording) :
    (effective «rabbi-hanina-b-gamliel» w ∧ ¬ effective «rabbi-meir» w) ↔
    w = .positiveOnly := by
  cases w <;> decide

theorem counterexample (w : Wording) :
    (effective «rabbi-hanina-b-gamliel» w ∧
      ¬ canaan «rabbi-hanina-b-gamliel» w) ↔ w ≠ .explicitCanaan := by
  cases w <;> decide

theorem uniqueText (w : Wording) :
    (canaan «rabbi-meir» w ∧ ¬ canaan «rabbi-hanina-b-gamliel» w) ↔
      w = .amongYou := by
  cases w <;> decide

theorem twoGaps (w : Wording) :
    ((effective «rabbi-meir» w ↔ effective «rabbi-hanina-b-gamliel» w) ∧
     (canaan «rabbi-meir» w ↔ canaan «rabbi-hanina-b-gamliel» w)) ↔
    w = .explicitCanaan := by
  cases w <;> decide

/-- In the parable we track just the fallback right, without assigning a share. -/
abbrev fallback (sage : Person) (hasClause : Bool) (paid : Nat) : Prop :=
  sage = «rabbi-hanina-b-gamliel» ∧ hasClause = true ∧ paid ≠ 200

theorem parableMatches (paid : Nat) (h : paid = 0 ∨ paid = 200) (w : Wording) :
    fallback «rabbi-hanina-b-gamliel» (decide (w = .explicitCanaan)) paid ↔
    paid = 0 ∧ canaan «rabbi-hanina-b-gamliel» w := by
  rcases h with rfl | rfl <;> cases w <;> decide

/-- On failure, the verse about Cain excludes a neutral outcome. -/
abbrev compatible (sage subject : Person) (clarified punished : Bool) : Prop :=
  sage = «rabbi-hanina-b-gamliel» ∧ subject = «cain» ∧
  (clarified = true → punished = true)

theorem neutralAlternative (clarified : Bool) :
    (∃ p q, compatible «rabbi-hanina-b-gamliel» «cain» clarified p ∧
      compatible «rabbi-hanina-b-gamliel» «cain» clarified q ∧ p ≠ q) ↔
    clarified = false := by
  cases clarified <;> decide

/-- Whether the stated clauses release Abraham's servant from this mission. -/
abbrev released (speaker : Person) (familyClause womanClause familyAgrees womanAgrees : Bool) : Prop :=
  speaker = «abraham» ∧
    ((familyClause = true ∧ familyAgrees = false) ∨
     (womanClause = true ∧ womanAgrees = false))

theorem familyException (f w : Bool) :
    (released «abraham» true true f w ∧ ¬ released «abraham» false true f w) ↔
    f = false ∧ w = true := by
  cases f <;> cases w <;> decide

theorem womanException (f w : Bool) :
    (released «abraham» true true f w ∧ ¬ released «abraham» true false f w) ↔
    f = true ∧ w = false := by
  cases f <;> cases w <;> decide

theorem independentClauses (fc wc : Bool) :
    (∀ f w, released «abraham» fc wc f w ↔ f = false ∨ w = false) ↔
    fc = true ∧ wc = true := by
  cases fc <;> cases wc <;> decide

end Talmud.DoubleCondition
