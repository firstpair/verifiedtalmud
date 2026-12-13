import VerifiedTalmud.Catalog

namespace Talmud.AcquiringForOthers
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Maaser Sheni 5:4:1,5–9.
Rabbi Redifa reports a disagreement without assigning the two views.
The words "give" in the Hebrew objection of segment 8 and "take" in
the local translation are retained as alternative readings. -/
structure Capacity where
  give : Bool
  take : Bool

inductive Rule where | inclusive | donor
  deriving DecidableEq

def eligible (v : Rule) (x : Capacity) : Prop :=
  x.give ∨ (v = .inclusive ∧ x.take)

/-- The conclusion drawn from Rabbi Joshua ben Levi, without
assigning him either part in Rabbi Redifa's reported pair. -/
def supports : Rule → Option Person
  | .inclusive => some «rabbi-yehoshua-b-levi»
  | .donor => none

theorem extra_representatives (r : Rule) (h : supports r = some «rabbi-yehoshua-b-levi»)
    (x : Capacity) :
    (eligible r x ∧ ¬ eligible .donor x) ↔ x.take ∧ x.give = false := by
  cases r <;> simp [supports,eligible] at *
  grind

theorem class_indistinguishable (r : Rule) (h : supports r = some «rabbi-yehoshua-b-levi»)
    (candidates : Capacity → Prop) :
    (∀ x, candidates x → (eligible r x ↔ eligible .donor x)) ↔
    ∀ x, candidates x → x.take = true → x.give = true := by
  cases r <;> simp [supports,eligible] at *

/-- A poor owner's right to receive is taken as sufficient. -/
theorem poor_owner_test (r : Rule) :
    (∀ x, x.take = true → eligible r x) ↔ supports r = some «rabbi-yehoshua-b-levi» := by
  cases r
  · simp [eligible,supports]
    grind
  · simp [eligible,supports]
    exact ⟨⟨false,true⟩,rfl,rfl⟩

/-- 5:4:8. The poor-person role and the administrator's capacity
are two possible explanations for acquisition on behalf of the poor.
The administrator's hand counts for them, not for private use. -/
structure Agent where
  poor : Bool
  steward : Bool
  giver : Bool

def capacity (a : Agent) : Capacity := ⟨a.giver, a.poor || a.steward⟩

inductive Evidence where | allocation | owner

def participant : Evidence → Person
  | .allocation => «rabbi-akiva»
  | .owner => «rabbi-yehoshua-b-levi»

/-- What is affirmed by each of the two passages? For the allocation
test ask whether the candidate rule can explain that particular award. -/
def fits (e : Evidence) (r : Rule) (a : Agent) : Prop :=
  match e with
  | .allocation => eligible r (capacity a)
  | .owner => ∀ x, x.take = true → eligible r x

theorem representative_not_personal (e : Evidence) (h : participant e = «rabbi-akiva»)
    (a : Agent) (noGift : a.giver = false) (wealth : a.poor = false) :
    fits e .inclusive a ↔ a.steward = true := by
  cases e <;> simp [participant,«rabbi-akiva»,«rabbi-yehoshua-b-levi»,
    fits,eligible,capacity,noGift,wealth] at *

theorem allocation_ambiguous (e : Evidence) (h : participant e = «rabbi-akiva») :
    ∃ a b, a.poor ≠ b.poor ∧ a.steward ≠ b.steward ∧
      (∀ v, fits e v a ↔ fits e v b) ∧ fits e .inclusive a := by
  cases e <;> simp [participant,«rabbi-akiva»,«rabbi-yehoshua-b-levi»] at h
  refine ⟨⟨true,false,false⟩,⟨false,true,false⟩,?_⟩
  simp [fits,eligible,capacity]

theorem role_does_not_repair_donor (e : Evidence) (h : participant e = «rabbi-akiva»)
    (a : Agent) :
    (fits e .inclusive a ∧ ¬ fits e .donor a) ↔
    (a.poor ∨ a.steward) ∧ a.giver = false := by
  cases e <;> simp [participant,«rabbi-akiva»,«rabbi-yehoshua-b-levi»,
    fits,eligible,capacity] at *
  grind

/-- Test the missing assignment of speakers. One attribution names
Jeremiah as the inclusive side, the other names his interlocutor. -/
def side (jeremiahInclusive : Bool) : Rule :=
  if jeremiahInclusive then .inclusive else .donor

def unordered (assignment : Bool) (test : Rule → Prop) :=
  test (side assignment) ∨ test (side (!assignment))

theorem attribution_open :
    (∀ t, unordered true t ↔ unordered false t) ∧
      ∃ x, eligible (side true) x ∧ ¬ eligible (side false) x := by
  constructor
  · intro t
    simp [unordered,or_comm]
  · exact ⟨⟨false,true⟩,by simp [eligible,side]⟩

end Talmud.AcquiringForOthers
