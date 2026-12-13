import VerifiedTalmud.Catalog

/-!
# Mourning before a festival and news received during it

SOURCE: Moed Katan 19a:6, 19b:2–7. The Mishnah gives eight days for
lifting the thirty-day restriction at a festival. Abba Shaul lets the
seventh count in both periods. Abaye and Rava differ on day seven
while both accept partial credit on day thirty.

DISPUTE: Moed Katan 20a:12–13, 20b:4. Rabbi Akiva distinguishes news
received within thirty days from later news. Rabbi Yohanan adopts this
distinction. Jerusalem Talmud Moed Katan 3:5:15, Venice edition, also
reports Rabbi Yohanan adopting thirty days, against a twelve-month
alternative. At 3:5:16 the colleagues and Rabbi Yose differ when the
thirtieth day passes during a festival. The Bavli names Rabbi Yose bar
Avin. We compare their results without identifying the unnamed patronymic
of the Jerusalem speaker with the Bavli's.

MODELING: We compare counts, not rulings for practice. The first model
tests thresholds after part of a numbered mourning day has elapsed.
It excludes special Sabbath cases and questions about missed haircuts.
The second model uses positive day numbers from the death, with day
thirty inside the recent interval. It concerns ordinary relatives and
the initial mourning period only. A seven-day result carries separate
thirty-day restrictions, not added to the seven. The one-day result
does not require twenty-four hours. No parental exceptions are modeled.
-/

namespace Talmud.MoedKatan

inductive Boundary
  | seven | thirty
  deriving DecidableEq

def Boundary.day : Boundary → Nat
  | .seven => 7
  | .thirty => 30

def credits (p : Person) (b : Boundary) : Prop :=
  p = Catalog.«abba-shaul» ∨ p = Catalog.«abaye» ∨ (p = Catalog.«rava» ∧ b = .thirty)

def reached (p : Person) (b : Boundary) (d : Nat) : Prop :=
  b.day < d ∨ (b.day = d ∧ credits p b)

theorem shaul_threshold (d : Nat) :
    (reached Catalog.«abba-shaul» .seven d ∧ ¬ 8 ≤ d) ↔ d = 7 := by
  simp [reached, credits, Boundary.day]
  omega

theorem precise_division (b : Boundary) (d : Nat) :
    (reached Catalog.«abaye» b d ∧ ¬ reached Catalog.«rava» b d) ↔
      b = .seven ∧ d = 7 := by
  cases b <;> simp [reached, credits, Boundary.day, Catalog.«abaye», Catalog.«rava»,
    Catalog.«abba-shaul»] <;> omega

theorem thirty_agreement (d : Nat) :
    (reached Catalog.«abaye» .thirty d ∧ reached Catalog.«rava» .thirty d) ↔ 30 ≤ d := by
  simp [reached, credits, Boundary.day]
  omega

/-- A count of the initial mourning days following a report. -/
def period (limit day : Nat) : Nat := if day ≤ limit then 7 else 1

def akiva (p : Person) (day days : Nat) : Prop :=
  p = Catalog.«rabbi-akiva» ∧ days = period 30 day

/-- The Sages impose the same period for a late report. -/
theorem sages_gap (day : Nat) :
    (¬ akiva Catalog.«rabbi-akiva» day 7) ↔ 30 < day := by
  simp [akiva, period]

def recent (p : Person) (day : Nat) : Prop :=
  p = Catalog.«rabbi-yochanan-b-napacha» ∧ day ≤ 30

theorem parallel (day : Nat) :
    recent Catalog.«rabbi-yochanan-b-napacha» day ↔
      akiva Catalog.«rabbi-akiva» day 7 := by
  simp [recent, akiva, period]

theorem twelve_month_gap (endOfYear day : Nat) :
    (day ≤ endOfYear ∧ ¬ recent Catalog.«rabbi-yochanan-b-napacha» day) ↔
      31 ≤ day ∧ day ≤ endOfYear := by
  simp [recent]
  omega

/-- Competing times of assessment. We extrapolate from the crossing
case only to compare these two computations. -/
inductive Assessment
  | receipt | resumption
  deriving DecidableEq

def afterFestival (a : Assessment) (heard wait : Nat) : Nat :=
  period 30 (match a with
    | .receipt => heard
    | .resumption => heard + wait)

theorem crossing (heard wait : Nat) :
    afterFestival .receipt heard wait ≠ afterFestival .resumption heard wait ↔
      heard ≤ 30 ∧ 30 < heard + wait := by
  simp [afterFestival, period]
  grind

theorem first_delay (heard wait : Nat) (h : heard ≤ 30) :
    (afterFestival .resumption heard wait = 7 ∧
      afterFestival .resumption heard (wait+1) = 1) ↔ wait = 30 - heard := by
  simp [afterFestival, period]
  omega

/-- Only the case expressly reported in the Bavli. -/
def reported (p : Person) (heard wait days : Nat) : Prop :=
  p = Catalog.«rebbi-yose-b-rebbu-abun» ∧ heard ≤ 30 ∧ 30 < heard + wait ∧ days = 1

theorem yose_comparison (heard wait : Nat) :
    reported Catalog.«rebbi-yose-b-rebbu-abun» heard wait 1 ↔
      afterFestival .receipt heard wait = 7 ∧ afterFestival .resumption heard wait = 1 := by
  simp [reported, afterFestival, period]

theorem last_recent_day (wait : Nat) :
    reported Catalog.«rebbi-yose-b-rebbu-abun» 30 wait 1 ↔ 0 < wait := by
  simp [reported]

theorem six_day_difference (heard wait : Nat)
    (h : reported Catalog.«rebbi-yose-b-rebbu-abun» heard wait 1) :
    afterFestival .receipt heard wait = afterFestival .resumption heard wait + 6 := by
  obtain ⟨h₁,h₂⟩ := (yose_comparison heard wait).mp h
  rw [h₁,h₂]

end Talmud.MoedKatan
