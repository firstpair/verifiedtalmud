import VerifiedTalmud.Catalog

namespace Talmud.MixedAdmissions
open Catalog
set_option autoImplicit false

/-! Shevuot 40b–41a. Analyze three explicitly delimited pairs
of cases. Keep partial admission and the oath of inducement separate. -/
inductive Part where | tools | coin
  deriving DecidableEq

def other : Part → Part | .tools => .coin | .coin => .tools

/-- Threshold on denial, with vessels excepted from the value test. -/
def meets (threshold money : Nat) (admitted : Part) :=
  other admitted = .tools ∨ threshold ≤ money

theorem different_directions (threshold money : Nat) :
    (¬ (meets threshold money .tools ↔ meets threshold money .coin)) ↔
    money < threshold := by
  simp [meets,other]

def ruling (p : Person) (admitted : Part) :=
  p = «rav-pappa» ∧ admitted = .coin

theorem recovers_pair (threshold money : Nat) :
    (∀ x, meets threshold money x ↔ ruling «rav-pappa» x) ↔
    money < threshold := by
  constructor
  · intro h
    simpa [meets,other,ruling] using h .tools
  · intro h x
    cases x <;> simp [meets,other,ruling] <;> omega

theorem claim_value_fails (threshold money : Nat) (small : money < threshold) :
    ¬ ∃ test : Nat → Prop, ∀ tools x, test (tools + money) ↔ meets threshold money x := by
  rintro ⟨test,h⟩
  exact (different_directions threshold money).mpr small
    ((h 1 .tools).symm.trans (h 1 .coin))

/-- Compare Shmuel's completed claim to the interruption in Rav
Anan's report. Avoid identifying the two amoraim reporting Yoḥanan. -/
inductive Claim where | finished | interrupted

def tradition : Claim → Person × Option Person
  | .finished => («shmuel-(amora)»,none)
  | .interrupted => («shmuel-(amora)»,some «rav-anan»)

def owes (c : Claim) (evasion : Prop) := c = .finished ∨ evasion

theorem incomplete_record (c : Claim)
    (h : tradition c = («shmuel-(amora)»,some «rav-anan»)) :
    ¬ ∃ fixed : Prop, ∀ evasion, fixed ↔ owes c evasion := by
  cases c <;> simp [tradition,owes] at *
  intro fixed
  exact ⟨¬ fixed,by grind⟩

theorem same_as_finished (c : Claim)
    (h : tradition c = («shmuel-(amora)»,some «rav-anan»)) (evasion : Prop) :
    (owes c evasion ↔ owes .finished evasion) ↔ evasion := by
  cases c <;> simp [tradition,owes] at *

inductive Version where | first | last

def reporter : Version → Option Person
  | .first => none
  | .last => some «rav-haviva»

def inducement (v : Version) (admittedEarlier : Prop) :=
  v = .first ∨ admittedEarlier

theorem disagreement (v : Version) (h : reporter v = some «rav-haviva») (prior : Prop) :
    (¬ (inducement .first prior ↔ inducement v prior)) ↔ ¬ prior := by
  cases v <;> simp [reporter,inducement] at *

theorem all_witnesses (prior : Prop) :
    (∀ v, inducement v prior) ↔ prior := by
  constructor
  · intro h
    simpa [inducement] using h .last
  · exact fun h _ => Or.inr h

end Talmud.MixedAdmissions
