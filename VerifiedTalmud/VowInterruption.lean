import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 13b:3–4, 14a:1–6, 14b:1–4.
MODEL: Rava's finite-term dilemma is distinct from the later dispute.
We compare two schedules, counting whole days without simultaneous credit.
For impurity only the credit for the interrupted personal term is measured.
-/

namespace Talmud.VowInterruption
open Catalog

/-- The two timing options posed in the question, for a term longer than the wait. -/
def option (speaker : Person) (wait total credited finish : Nat) : Prop :=
  speaker = «rava» ∧ wait < total ∧ credited + finish = wait + 30 + total ∧
  (credited = 0 ∨ (credited = wait ∧ credited + 30 ≤ total))

theorem possibility (wait total : Nat) (h : 0 < wait) :
    (∃ finish, option «rava» wait total wait finish) ↔ wait + 30 ≤ total := by
  simp only [option, true_and]
  constructor
  · rintro ⟨_, _⟩
    omega
  · intro
    exact ⟨total + 30, by omega⟩

theorem forcedDelay (finish credit : Nat) (h : option «rava» 20 30 credit finish) :
    credit = 0 ∧ finish = 80 := by
  unfold option at h
  omega

theorem longQuestion (finish : Nat) :
    (∃ credit, option «rava» 20 100 credit finish) ↔ finish = 130 ∨ finish = 150 := by
  constructor
  · rintro ⟨c, h⟩
    unfold option at h
    omega
  · rintro (rfl | rfl)
    · exact ⟨20, by simp [option]⟩
    · exact ⟨0, by simp [option]⟩

theorem resolved (finish credit : Nat) (h : option «rava» 20 100 credit finish)
    (remaining : 100 - credit = 80) :
    finish = 130 ∧ credit = 20 ∧ finish + 20 = 150 := by
  unfold option at h
  omega

/-- The reports agree on each sage's answer across the two interruptions.
    The middle policy is a possible concession, never assigned to either sage. -/
inductive Context where | son | tzaraat
  deriving DecidableEq

def credit (sage : Person) (ctx : Context) (prior left : Nat) : Prop :=
  match ctx with
  | .son => (sage = «rabbi-yochanan-b-napacha» ∧ left = 0) ∨
            (sage = «rabbi-shimon-b-lakish» ∧ left = prior)
  | .tzaraat => (sage = «rabbi-yochanan-b-napacha» ∧ left = 0) ∨
                (sage = «rabbi-shimon-b-lakish» ∧ left = prior)

def concession (ctx : Context) (prior : Nat) : Nat :=
  if ctx = .son then 0 else prior

theorem difference (ctx : Context) (prior j l : Nat)
    (hj : credit «rabbi-yochanan-b-napacha» ctx prior j)
    (hl : credit «rabbi-shimon-b-lakish» ctx prior l) : l = j + prior := by
  cases ctx <;> simp [credit, «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»] at hj hl <;> omega

theorem remainingDays (ctx : Context) (prior total j l : Nat)
    (h : prior ≤ total)
    (hj : credit «rabbi-yochanan-b-napacha» ctx prior j)
    (hl : credit «rabbi-shimon-b-lakish» ctx prior l) :
    total - j = total - l + prior ∧ (total - j = total - l ↔ prior = 0) := by
  have d := difference _ _ _ _ hj hl
  cases ctx <;> simp [credit, «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»] at hj <;> omega

theorem needSecondReport (prior : Nat) (h : 0 < prior) :
    ∀ ctx, credit «rabbi-yochanan-b-napacha» ctx prior (concession ctx prior) ↔
    ctx = .son := by
  intro ctx
  cases ctx <;> simp [credit, concession, «rabbi-yochanan-b-napacha»,
    «rabbi-shimon-b-lakish», Nat.ne_of_gt h]

theorem needFirstReport (prior : Nat) (h : 0 < prior) :
    ∀ ctx, credit «rabbi-shimon-b-lakish» ctx prior (concession ctx prior) ↔
    ctx = .tzaraat := by
  intro ctx
  cases ctx <;> simp [credit, concession, «rabbi-yochanan-b-napacha»,
    «rabbi-shimon-b-lakish», Ne.symm (Nat.ne_of_gt h)]

end Talmud.VowInterruption
