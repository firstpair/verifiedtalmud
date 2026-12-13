import VerifiedTalmud.Catalog

/-!
# Counting Nazirite terms and distinguishing the language of a vow

SOURCE: Nazir 5a:15–17, 5b:2–8, 6a:2–6, 16a:4–6. Rabbi Pappeyas
testifies to day 59 after a first shaving on day 30. Venice Yerushalmi
3:2:1 agrees. We keep the ordinary schedule apart from validity after
the fact. No impurity, release, or interruption is modeled.

DISPUTE: For an unspecified term the Bavli gives Rav Matna thirty days
with a partial final day and Bar Padda twenty-nine days before shaving.
Venice Yerushalmi 1:3:2 draws a different conclusion from Bar Kappara's
thirty days. Its attribution of the opposing ruling varies between
Jonathan and Yohanan (compare 3:1:2). We do not identify that speaker.

SOURCE: Bavli 7b:3–6 compares Rav's treatment of extra wording with
Rabbi Akiva's reasoning about a sale. It does not give Rabbi Akiva a
direct ruling on the vow. Venice Yerushalmi 1:3:4 reports Rav, then
quotes Rabbi Yishmael and Rabbi Akiva directly on two vow formulations.

MODELING: Number the starting day one. A boundary is a shaving day.
Measure the elapsed days from one boundary to the next, crediting a
partial day only where explicitly indicated. A later day passes a
minimum test. Iteration beyond the two periods in the text is arithmetic
extrapolation. The wording model separately counts terms, not elapsed
days, and totals only independent cases. Unreported readings stay absent.
-/

namespace Talmud.Nazir

inductive Count
  | partialDay | shorter | full
  deriving DecidableEq

def Count.speaker : Count → Person
  | .partialDay => Catalog.«rav-matenah»
  | .shorter => Catalog.«bar-padda»
  | .full => Catalog.«bar-kappara»

def target : Count → Nat
  | .shorter => 29
  | _ => 30

def credit : Count → Nat
  | .partialDay => 1
  | _ => 0

def sufficient (c : Count) (start finish : Nat) : Prop :=
  start + target c ≤ finish + credit c

theorem bavli_equivalent (m p : Count) (hm : m.speaker = Catalog.«rav-matenah»)
    (hp : p.speaker = Catalog.«bar-padda») (start finish : Nat) :
    (sufficient m start finish ↔ sufficient p start finish) ∧
    (sufficient p start finish ↔ start + 29 ≤ finish) := by
  cases m <;> cases p <;>
    simp [Count.speaker, Catalog.«rav-matenah», Catalog.«bar-padda»,
      Catalog.«bar-kappara»] at hm hp
  simp [sufficient, target, credit] <;> omega

theorem same_target_different_result (m k : Count)
    (hm : m.speaker = Catalog.«rav-matenah») (hk : k.speaker = Catalog.«bar-kappara»)
    (day : Nat) :
    target m = target k ∧
    ((sufficient m 1 day ∧ ¬ sufficient k 1 day) ↔ day = 30) := by
  cases m <;> cases k <;>
    simp [Count.speaker, Catalog.«rav-matenah», Catalog.«bar-padda»,
      Catalog.«bar-kappara»] at hm hk
  simp [sufficient, target, credit] <;> omega

/-- Iterate the earliest boundary, starting at day one. -/
def earliest (c : Count) : Nat → Nat
  | 0 => 1
  | n + 1 => earliest c n + (target c - credit c)

theorem earliest_formula (c : Count) (n : Nat) :
    earliest c n = 1 + n * (target c - credit c) := by
  induction n with
  | zero => simp [earliest]
  | succ n ih => simp [earliest, ih, Nat.succ_mul, Nat.add_assoc]

theorem accumulated_gap (m k : Count)
    (hm : m.speaker = Catalog.«rav-matenah») (hk : k.speaker = Catalog.«bar-kappara»)
    (n : Nat) : earliest k n = earliest m n + n := by
  cases m <;> cases k <;>
    simp [Count.speaker, Catalog.«rav-matenah», Catalog.«bar-padda»,
      Catalog.«bar-kappara»] at hm hk
  simp [earliest_formula, target, credit] <;> omega

/-- The day-30 case of Rabbi Pappeyas's testimony. -/
def testimony (witness : Person) (scheduled accepted : Nat) : Prop :=
  witness = Catalog.«rabbi-pappeyas» ∧ scheduled = 60 ∧ accepted = 59

theorem testimony_is_sharp (scheduled accepted : Nat)
    (h : testimony Catalog.«rabbi-pappeyas» scheduled accepted)
    (c : Count) (hc : c.speaker = Catalog.«rav-matenah» ∨ c.speaker = Catalog.«bar-padda») :
    earliest c 2 = accepted ∧ accepted + 1 = scheduled ∧
      sufficient c 30 accepted ∧ ¬ sufficient c 30 (accepted - 1) := by
  rcases h with ⟨_, rfl, rfl⟩
  cases c <;> simp [Count.speaker, Catalog.«rav-matenah», Catalog.«bar-padda»,
    Catalog.«bar-kappara»] at hc
  all_goals simp [earliest, target, credit, sufficient]

theorem day59_forces_day30 (c : Count) (middle : Nat) :
    (sufficient c 1 middle ∧ sufficient c middle 59) ↔
      middle = 30 ∧ c ≠ .full := by
  cases c <;> simp [sufficient, target, credit] <;> omega

inductive Wording
  | compact     -- thirty-one days
  | split       -- thirty days and one day
  | additional  -- thirty days and in addition one day
  deriving DecidableEq

/-- Each table records only the forms actually considered by the speaker. -/
def reading (p : Person) (w : Wording) : Option Nat :=
  match w with
  | .compact => if p = Catalog.«rav» then some 1 else none
  | .split =>
    if p = Catalog.«rav» then some 2
    else if p = Catalog.«rabbi-yishmael-b-elisha» ∨ p = Catalog.«rabbi-akiva» then some 1
    else none
  | .additional =>
    if p = Catalog.«rabbi-yishmael-b-elisha» then some 2
    else if p = Catalog.«rabbi-akiva» then some 1 else none

theorem rav_wording (w : Wording) :
    reading Catalog.«rav» w = some 2 ↔ w = .split := by
  cases w <;> decide

theorem jerusalem_dispute (w : Wording) (h : w ≠ .compact) :
    (reading Catalog.«rabbi-yishmael-b-elisha» w ≠ reading Catalog.«rabbi-akiva» w) ↔
      w = .additional := by
  cases w <;> first | contradiction | decide

theorem shared_wording (w : Wording) (r a : Nat) :
    (reading Catalog.«rav» w = some r ∧ reading Catalog.«rabbi-akiva» w = some a) ↔
      w = .split ∧ r = 2 ∧ a = 1 := by
  cases w <;> simp [reading, Catalog.«rav», Catalog.«rabbi-yishmael-b-elisha»,
    Catalog.«rabbi-akiva»] <;> omega

/-- Sum term counts over independently interpreted declarations. -/
def total (p : Person) : List Wording → Option Nat
  | [] => some 0
  | w :: ws => do
    let k ← reading p w
    let rest ← total p ws
    return k + rest

theorem additional_count (ws : List Wording) (h : .compact ∉ ws) :
    total Catalog.«rabbi-yishmael-b-elisha» ws = some (ws.length + ws.count .additional) ∧
    total Catalog.«rabbi-akiva» ws = some ws.length := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    have ht : .compact ∉ ws := fun hm => h (List.mem_cons_of_mem w hm)
    obtain ⟨hi, ha⟩ := ih ht
    cases w
    · exact False.elim (h (by simp))
    all_goals
      simp only [total, hi, ha]
      simp [reading, Catalog.«rav», Catalog.«rabbi-yishmael-b-elisha»,
        Catalog.«rabbi-akiva»]
      omega

end Talmud.Nazir
