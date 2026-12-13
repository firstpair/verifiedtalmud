import VerifiedTalmud.Catalog

namespace Talmud.LostProperty
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Bava Metzia 2:5:3–7.
Narratives about returning valuable objects. Reasoning about motives
and incentives is conditional. The model assigns no modern legal rule
and infers no obligation from a single act. -/

/-- DISPUTE: the objection permits keeping the find. Shimon values
hearing praise of God above any material gain. A score in natural
numbers below represents the material part alone. -/
structure Outcome where
  praise : Bool
  gain : Nat

def better (subject : Person) (a b : Outcome) : Prop :=
  subject = «shimon-b-shetach» ∧
    ((a.praise ∧ b.praise = false) ∨ (a.praise = b.praise ∧ b.gain < a.gain))

theorem separating_choices (a b : Outcome) :
    (better «shimon-b-shetach» a b ∧ ¬ b.gain < a.gain) ↔
    a.praise ∧ b.praise = false ∧ a.gain ≤ b.gain := by
  simp [better]
  grind

theorem finite_bonus_fails (bonus : Nat) :
    ¬ ∀ a b : Outcome, better «shimon-b-shetach» a b →
      b.gain + (if b.praise then bonus else 0) <
      a.gain + (if a.praise then bonus else 0) := by
  intro h
  have bad := h ⟨true,0⟩ ⟨false,bonus⟩ ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
  simp at bad

/-- 2:5:5. Distinguish handing the object back from the subsequent
offer to let the finder keep it. The opening is bracketed in the witness. -/
def sequenceOfEvents (p : Person) (found handed offer : Nat) : Prop :=
  p = «abba-oshaia-from-tireh» ∧ found < handed ∧ handed < offer

theorem no_prior_release (found handed offer : Nat)
    (h : sequenceOfEvents «abba-oshaia-from-tireh» found handed offer) :
    ¬ ∃ t, found ≤ t ∧ t ≤ handed ∧ offer ≤ t := by
  obtain ⟨_,_,late⟩ := h
  rintro ⟨t,_,a,b⟩
  omega

/-- SOURCE: a return after the proclaimed window by someone present
in town who heard the proclamation. Day 1 is the first eligible day. -/
structure Return where
  present : Bool
  heard : Bool
  day : Nat

def account (who : Person) (x : Return) : Prop :=
  who = «rabbi-shmuel-b-sustrai» ∧ x.present ∧ x.heard ∧ 30 < x.day

def reward (deadline day : Nat) := 0 < day ∧ day ≤ deadline

theorem timing_incompatible (x : Return) (report : account «rabbi-shmuel-b-sustrai» x) :
    ¬ reward 30 x.day ∧ ¬ (x.present = false ∨ x.heard = false) := by
  obtain ⟨_,a,b,k⟩ := report
  simp [reward,a,b]
  omega

theorem changed_deadline (d : Nat) :
    (∃ x, account «rabbi-shmuel-b-sustrai» x ∧ reward d x.day) ↔ 30 < d := by
  constructor
  · rintro ⟨x,⟨_,_,_,late⟩,_,paid⟩
    omega
  · intro h
    exact ⟨⟨true,true,31⟩,⟨rfl,rfl,rfl,by decide⟩,by decide,h⟩

/-- An observer's explanation is a set of days consistent with the
claimed motive. To test the timing argument specify which days the
hypothesis would allow. The passage does not prove a psychological law. -/
theorem motive_excluded (fits : Nat → Prop) :
    (∀ x, account «rabbi-shmuel-b-sustrai» x → ¬ fits x.day) ↔
    ∀ d, fits d → d ≤ 30 := by
  constructor
  · intro h d hd
    by_cases late : 30 < d
    · exact False.elim (h ⟨true,true,d⟩ ⟨rfl,rfl,rfl,late⟩ hd)
    omega
  · rintro h x ⟨_,_,_,late⟩ fit
    have := h _ fit
    omega

theorem day_not_recoverable (bound : Nat) :
    ∃ x y, account «rabbi-shmuel-b-sustrai» x ∧
      account «rabbi-shmuel-b-sustrai» y ∧ x.day + bound < y.day := by
  refine ⟨⟨true,true,31⟩,⟨true,true,32+bound⟩,?_,?_,?_⟩ <;> simp [account] <;> omega

/-- 2:5:7. The dispute Alexander hears: the buyer excludes the hoard,
the seller includes it. Each thus rejects it for himself. -/
inductive Destination where | seller | buyer | children | crown
  deriving DecidableEq

def compatible (visitor : Person) (result : Destination) : Prop :=
  visitor = «alexander» ∧ result ≠ .buyer ∧ result ≠ .seller

theorem disclaimers_leave_choice (d : Destination) :
    compatible «alexander» d ↔ d = .children ∨ d = .crown := by
  cases d <;> simp [compatible]

/-- Compare only how the treasure is allocated. No division between the
children or identification of a particular parent with the son is assumed. -/
def treasury (respondent : Person) (d : Destination) (total : Nat) : Nat :=
  if respondent = «alexander» ∧ d = .crown then total else 0

theorem family_condition (d : Destination) (n : Nat) (positive : 0 < n) :
    (compatible «alexander» d ∧ treasury «alexander» d n = 0) ↔ d = .children := by
  cases d <;> simp [compatible,treasury] <;> omega

end Talmud.LostProperty
