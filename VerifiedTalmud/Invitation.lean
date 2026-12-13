import VerifiedTalmud.Catalog

/-!
Jerusalem Berakhot 7:2:2–5. Examine a proposed inference concerning
zimmun. In the argument, saying the Name can be understood as a
greater demand or as the very reason for allowing an exception.
We fix the child in question and vary only the size of the quorum.
-/
namespace Talmud.Invitation
open Catalog

inductive Group | three | ten deriving DecidableEq
open Group

def invokes : Group → Bool
  | three => false
  | ten => true

abbrev Rule := Group → Bool

/-- Permission extends to groups making no greater demand. -/
def transfer (r : Rule) := ∀ a b, invokes b ≤ invokes a → r a = true → r b = true

theorem transfer_criterion (r : Rule) :
    transfer r ↔ (r ten = true → r three = true) := by
  constructor
  · intro h
    exact h ten three (by decide)
  · intro h a b le allowed
    cases a <;> cases b <;> first | assumption | exact h allowed | exact False.elim ((by decide : ¬ (true ≤ false)) le)

/-- The text calls the respondent Rabbi Yose without a patronymic.
    Keep his role distinct without inferring a specific catalog identity. -/
inductive Reading | proposal (speaker : Person) | reply

def position : Reading → Rule → Prop
  | .proposal p, r => p = «rabbi-yaakov-b-zavdi» ∧ r ten = true ∧ transfer r
  | .reply, r => r = invokes

theorem proposed (r : Rule) :
    position (.proposal «rabbi-yaakov-b-zavdi») r ↔ r = fun _ => true := by
  simp [position,transfer_criterion]
  constructor
  · rintro ⟨h,g⟩
    funext a
    cases a <;> simp [h,g]
  · rintro rfl
    simp

theorem objection :
    ∃ r, position .reply r ∧ r ten = true ∧ ¬ transfer r := by
  refine ⟨invokes,rfl,rfl,?_⟩
  simp [transfer_criterion,invokes]

theorem complete_alternatives (r : Rule) :
    r ten = true ↔ position (.proposal «rabbi-yaakov-b-zavdi») r ∨
      position .reply r := by
  rw [proposed]
  constructor
  · intro h
    cases k : r three
    · right
      change r = invokes
      funext g
      cases g <;> simp [k,h,invokes]
    · left
      funext g
      cases g <;> assumption
  · rintro (rfl | h)
    · rfl
    · change r = invokes at h
      rw [h]
      rfl

theorem disagreement (r s : Rule) (hr : position (.proposal «rabbi-yaakov-b-zavdi») r)
    (hs : position .reply s) (g : Group) :
    r g ≠ s g ↔ g = three := by
  rw [proposed] at hr
  change s = invokes at hs
  rw [hr,hs]
  cases g <;> decide

/- 7:2:5 names the two reporters but leaves their criteria unassigned. -/
structure Child where
  understands : Bool
  knowsWhom : Bool

def accepts (reporter : Person) (firstMeaning : Bool) (c : Child) : Bool :=
  if decide (reporter = «rav-huna») = firstMeaning then c.understands else c.knowsWhom

theorem criterion_independent (c : Child) (assignment : Bool) :
    (accepts «rav-huna» assignment c = accepts «rav-yehudah-b-yechezkel» assignment c) ↔
    c.understands = c.knowsWhom := by
  cases assignment <;> simp [accepts,
    show «rav-yehudah-b-yechezkel» ≠ «rav-huna» by decide, eq_comm]

theorem cannot_assign (c : Child) (h : c.understands ≠ c.knowsWhom) (a : Bool) :
    accepts «rav-huna» a c ≠ accepts «rav-huna» (!a) c ∧
    accepts «rav-huna» a c = accepts «rav-yehudah-b-yechezkel» (!a) c := by
  cases a <;> simp [accepts,h,Ne.symm h,
    show «rav-yehudah-b-yechezkel» ≠ «rav-huna» by decide]

end Talmud.Invitation
