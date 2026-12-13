import VerifiedTalmud.Catalog

namespace Talmud.TitheSeasons
open Catalog

/- SOURCE: Jerusalem Shekalim 3:1:1–2. The bracketed explanation
uses half of thirty days. Dates below are day numbers on a common
line. No assumption about month lengths or inclusive counting. -/
def schedule (speaker interpreter : Person) (festival session : Nat) :=
  speaker = Person.akiva ∧ interpreter = «rabbi-abahu» ∧ 2 * session + 30 = 2 * festival

theorem lead (festival session : Nat) :
    schedule Person.akiva «rabbi-abahu» festival session ↔ session + 15 = festival := by
  simp [schedule]
  omega

theorem intervals (a b x y : Nat) (h : schedule Person.akiva «rabbi-abahu» a x)
    (k : schedule Person.akiva «rabbi-abahu» b y) :
    (x < y ↔ a < b) ∧ y - x = b - a := by
  rw [lead] at h k
  omega

/- SOURCE: 3:1:3–4. Compare two candidate year boundaries over
consecutive Av, Elul, Tishrei, holding all other tests fixed.
Rabbi Meir begins at Elul. The competing Tishrei boundary is
also stated in the anonymous quotation at 3:1:4. -/
inductive Month where | av | elul | tishrei
  deriving DecidableEq
open Month
def together (speaker : Option Person) (x y : Month) :=
  (speaker = some «rabbi-meir» ∧ (x = av ↔ y = av)) ∨
  (speaker = none ∧ (x = tishrei ↔ y = tishrei))

def isolated (speaker : Person) (x y : Month) :=
  speaker = «shimon-b-azzai» ∧ x = y

theorem shared_pairs (x y : Month) :
    (together (some «rabbi-meir») x y ∧ together none x y) ↔
    isolated «shimon-b-azzai» x y := by
  cases x <;> cases y <;> unfold together isolated <;> decide

theorem maximal (r : Month → Month → Prop)
    (a : ∀ x y, r x y → together (some «rabbi-meir») x y)
    (b : ∀ x y, r x y → together none x y) :
    ∀ x y, r x y → isolated «shimon-b-azzai» x y :=
  fun x y h => (shared_pairs x y).mp ⟨a x y h,b x y h⟩

def reaches (speaker : Option Person) (a e t : Nat) :=
  (speaker = some «rabbi-meir» ∧ (10 ≤ a ∨ 10 ≤ e + t)) ∨
  (speaker = none ∧ (10 ≤ a + e ∨ 10 ≤ t))

def alone (speaker : Person) (a e t : Nat) :=
  speaker = «shimon-b-azzai» ∧ (10 ≤ a ∨ 10 ≤ e ∨ 10 ≤ t)

theorem different_tens (a e t : Nat) :
    (reaches (some «rabbi-meir») a e t ∧ reaches none a e t ∧
      ¬ alone «shimon-b-azzai» a e t) ↔
    a < 10 ∧ e < 10 ∧ t < 10 ∧ 10 ≤ a + e ∧ 10 ≤ e + t := by
  simp [reaches,alone]
  omega

theorem fifteen :
    reaches (some «rabbi-meir») 5 5 5 ∧ reaches none 5 5 5 ∧
    ¬ alone «shimon-b-azzai» 5 5 5 := by
  rw [different_tens]
  decide

/- The second five-plus-five example at 3:1:3 says Av and
Tishrei combine. Both candidate boundaries block that result
for consecutive Av and Tishrei. Distinguish a possible reading
where Tishrei precedes Av without claiming a unique solution. -/
theorem consecutive_problem :
    ¬ reaches (some «rabbi-meir») 5 0 5 ∧ ¬ reaches none 5 0 5 ∧
    ¬ alone «shimon-b-azzai» 5 0 5 := by
  unfold reaches alone
  decide

/-- Index years from Tishrei. In the Elul reckoning Av belongs
to its Tishrei year and Elul begins the next one. -/
def year (speaker : Option Person) (m : Month) (y : Nat) :=
  if speaker = some «rabbi-meir» ∧ m = elul then y + 1 else y

theorem earlier_tishrei (y : Nat) :
    year (some «rabbi-meir») av y = year (some «rabbi-meir») tishrei y ∧
    year none av y = year none tishrei y ∧
    year (some «rabbi-meir») elul y = year (some «rabbi-meir») tishrei (y+1) ∧
    year none elul y ≠ year none tishrei (y+1) := by
  simp [year]

/- 3:1:4. Yields and eligibility are separate. A seven-day
delay inferred from the contrast of 22 with 29 is modeled in
elapsed whole days. The opposing reading admits an animal even
while short of time. -/
def earlyEntry (reporter teacher authority : Person) (day : Nat) :=
  reporter = «rebbi-shammai» ∧ teacher = «rebbi-abun-b-rebbi-hiyya» ∧
  authority = «shimon-bar-yochai» ∧ 1 ≤ day ∧ day ≤ 29

theorem final_week (day : Nat) :
    (earlyEntry «rebbi-shammai» «rebbi-abun-b-rebbi-hiyya» «shimon-bar-yochai» day ∧
      ¬ day + 7 ≤ 29) ↔ 23 ≤ day ∧ day ≤ 29 := by
  simp [earlyEntry]
  omega

def deferred (speaker : Person) (day next : Nat) :=
  speaker = «shimon-b-azzai» ∧ 1 ≤ day ∧ day ≤ 29 ∧ 29 < day + 7 ∧ day + 7 ≤ next

theorem next_session (next : Nat) :
    (∀ d, 23 ≤ d → d ≤ 29 → deferred «shimon-b-azzai» d next) ↔ 36 ≤ next := by
  constructor
  · intro h
    exact (h 29 (by decide) (by decide)).2.2.2.2
  · intro h d l r
    simp [deferred]
    omega

end Talmud.TitheSeasons
