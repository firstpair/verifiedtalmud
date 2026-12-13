import VerifiedTalmud.Catalog

namespace Talmud.ImpossibleTerms
open Catalog

/- SOURCE: Jerusalem Nazir 2:4:1–3. The Mishnah distinguishes
an express reservation, ignorance of the wine restriction, and
an expectation of a personal exception. Keep the unattributed
first ruling separate from the two explicit disputes.

MODELING: compare the result for wine alone. A classification
does not settle all consequences of the vow. -/
inductive Mistake where | unaware | expectedException
  deriving DecidableEq
open Mistake

def forbidden (p : Option Person) (m : Mistake) :=
  (p = none ∧ m = unaware) ∨
  (p = some «shimon-bar-yochai» ∧ m = expectedException)

theorem reversed (m : Mistake) :
    forbidden (some «shimon-bar-yochai») m ↔ ¬ forbidden none m := by
  cases m <;> simp [forbidden]

theorem distinguishes (p : Option Person)
    (known : p = none ∨ p = some «shimon-bar-yochai») (m n : Mistake) :
    (forbidden p m ↔ forbidden p n) ↔ m = n := by
  rcases known with rfl | rfl <;> cases m <;> cases n <;> simp [forbidden]

theorem no_outcome_only :
    ¬ ∃ infer : Prop → Mistake, ∀ m,
      infer (forbidden none m) = m ∧ infer (forbidden (some «shimon-bar-yochai») m) = m := by
  rintro ⟨f,h⟩
  have a := (h unaware).1
  have b := (h expectedException).2
  simp [forbidden] at a b
  exact (by decide : unaware ≠ expectedException) (a.symm.trans b)

/- SOURCE: :2. The baraita compares positive and negative
conditions concerning impossible acts. Only the positive case
explicitly names Yehuda ben Tema. Model the positive treatment
as deemed fulfillment. Do not fill in his negative case.

MODELING: an action is a proposition over possible situations.
A positive condition requires its occurrence and a negative
one its absence. No practical advice about documents. -/
inductive Polarity where | positive | negative
  deriving DecidableEq
open Polarity

def met (kind : Polarity) (action : Prop) :=
  match kind with
  | positive => action
  | negative => ¬ action

def deemed (p : Person) (possible actual : Prop) :=
  p = «yehudah-b-tema» ∧ (actual ∨ ¬ possible)

theorem impossible_pair (possible actual : Prop) (sound : actual → possible)
    (absent : ¬ possible) :
    met negative actual ∧ ¬ met positive actual ∧ deemed «yehudah-b-tema» possible actual := by
  exact ⟨fun h => absent (sound h),fun h => absent (sound h),rfl,Or.inr absent⟩

theorem exact_difference (possible actual : Prop) (sound : actual → possible) :
    (deemed «yehudah-b-tema» possible actual ∧ ¬ met positive actual) ↔ ¬ possible := by
  simp [deemed, met]
  grind

theorem failure_alone_insufficient :
    ¬ ∃ decideByOutcome : Prop → Prop, ∀ possible actual : Prop, (actual → possible) →
      (decideByOutcome actual ↔ deemed «yehudah-b-tema» possible actual) := by
  rintro ⟨f,h⟩
  have a := h False False id
  have b := h True False False.elim
  simp [deemed] at a b
  contradiction


end Talmud.ImpossibleTerms
