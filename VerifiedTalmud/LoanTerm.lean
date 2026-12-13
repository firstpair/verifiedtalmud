import VerifiedTalmud.Catalog

/-!
Makkot 3a–b and Jerusalem Makkot 1:2. These are textual models.
A cycle boundary is measured in year slots, demand in elapsed days.
We consider only the first boundary, without later payments or default.
-/
namespace Talmud.LoanTerm
open Catalog

def boundary (first n : Nat) := first + 7 * n

theorem decade (first : Nat) (h : 1 ≤ first) (k : first ≤ 7) :
    boundary first 0 < 10 ∧ (boundary first 1 ≤ 10 ↔ first ≤ 3) ∧
    ∀ n, 2 ≤ n → 10 < boundary first n := by
  unfold boundary
  refine ⟨by omega, by omega, ?_⟩
  intro n hn
  omega

inductive Reading | eventual | present deriving DecidableEq
inductive Loan | ordinary | pledge | courtNotes deriving DecidableEq
open Reading Loan

/-- The same speaker and transmitter occur in two versions.
    In both, the debt eventually falls due. -/
def remits (reporter speaker : Person) (v : Reading) (l : Loan) (year term : Nat) :=
  reporter = «rav-yehudah-b-yechezkel» ∧ speaker = «shmuel-(amora)» ∧
  l = ordinary ∧ (v = eventual ∨ term ≤ year)

theorem disagreement (l : Loan) (y t : Nat) :
    (remits «rav-yehudah-b-yechezkel» «shmuel-(amora)» eventual l y t ∧
    ¬ remits «rav-yehudah-b-yechezkel» «shmuel-(amora)» present l y t) ↔
    l = ordinary ∧ y < t := by
  simp [remits]
  grind

theorem ten_year_split (first : Nat) (h : 1 ≤ first) (k : first ≤ 7) :
    remits «rav-yehudah-b-yechezkel» «shmuel-(amora)» eventual ordinary (boundary first 0) 10 ∧
    ¬ remits «rav-yehudah-b-yechezkel» «shmuel-(amora)» present ordinary (boundary first 0) 10 :=
  (disagreement ..).mpr ⟨rfl, (decade first h k).1⟩

def explains (p : Person) (l : Loan) := p = rava ∧ (l = pledge ∨ l = courtNotes)

theorem rava_both_versions (l : Loan) (h : explains rava l) (v : Reading) (y t : Nat) :
    ¬ remits «rav-yehudah-b-yechezkel» «shmuel-(amora)» v l y t := by
  unfold explains at h
  unfold remits
  grind

theorem no_inference (y : Nat) (h : y < 10) :
    (∀ l, explains rava l →
      (remits «rav-yehudah-b-yechezkel» «shmuel-(amora)» eventual l y 10 ↔
       remits «rav-yehudah-b-yechezkel» «shmuel-(amora)» present l y 10)) ∧
    ¬ (∀ l, remits «rav-yehudah-b-yechezkel» «shmuel-(amora)» eventual l y 10 ↔
             remits «rav-yehudah-b-yechezkel» «shmuel-(amora)» present l y 10) := by
  constructor
  · intro l hl
    simp [rava_both_versions l hl]
  · intro same
    obtain ⟨yes,no⟩ := (disagreement ordinary y 10).mpr ⟨rfl,h⟩
    exact no ((same ordinary).mp yes)

/-- The Jerusalem report does not assign the two explanations by name.
    Do not silently identify its prozbul with the Bavli's court notes. -/
inductive Account | security | prozbul deriving DecidableEq
open Account
def possible (p : Person) (f : Person → Account) :=
  p = «rebbi-huna» ∧ f «rav-nachman-b-yaakov» ≠ f «rav-sheshet»

theorem complementary (f : Person → Account) (h : possible «rebbi-huna» f) :
    (f «rav-nachman-b-yaakov» = security ↔ f «rav-sheshet» = prozbul) ∧
    (f «rav-nachman-b-yaakov» = prozbul ↔ f «rav-sheshet» = security) := by
  unfold possible at h
  cases hn : f «rav-nachman-b-yaakov» <;> cases hs : f «rav-sheshet» <;> grind

theorem cannot_assign (a : Account) :
    ∃ f, possible «rebbi-huna» f ∧ f «rav-nachman-b-yaakov» = a ∧ f «rav-sheshet» ≠ a := by
  cases a
  · exact ⟨fun p => if p = «rav-nachman-b-yaakov» then security else prozbul, by unfold possible; decide⟩
  · exact ⟨fun p => if p = «rav-nachman-b-yaakov» then prozbul else security, by unfold possible; decide⟩

inductive Condition | noDemand | noRelease deriving DecidableEq
open Condition
def report (p source : Person) (c : Condition) : Option Bool :=
  if source ≠ rav then none
  else if (p = «rav-amram» ∨ p = «rav-matenah») ∧ c = noDemand then some true
  else if p = «rebbi-yose-b-rebbu-abun» ∧ c = noRelease then some false
  else none

theorem compatible_reports :
    ∃ outcome : Condition → Bool, ∀ p c b, report p rav c = some b → outcome c = b := by
  refine ⟨fun c => decide (c = noDemand), ?_⟩
  intro p c b
  cases c <;> simp [report] <;> split <;> simp <;> grind

theorem cannot_merge (outcome : Condition → Bool)
    (h : ∀ p c b, report p rav c = some b → outcome c = b) :
    report «rav-amram» rav noDemand = report «rav-matenah» rav noDemand ∧
    report «rebbi-yose-b-rebbu-abun» rav noRelease ≠ report «rav-amram» rav noDemand ∧
    outcome noDemand ≠ outcome noRelease := by
  refine ⟨by decide, by decide, ?_⟩
  rw [h «rav-amram» noDemand true (by decide), h «rebbi-yose-b-rebbu-abun» noRelease false (by decide)]
  decide

inductive Form | written | oral deriving DecidableEq
/-- Only whether the thirty-day bar applies, leaving other restrictions open. -/
def barred (p : Person) (form : Form) (days : Nat) :=
  (p = rav ∨ p = «shmuel-(amora)» ∨ (p = «rabbah-bar-bar-chanah» ∧ form = .written)) ∧ days < 30

theorem uniform_wait (d : Nat) (f : Form) :
    (barred rav f d ↔ barred «shmuel-(amora)» .oral d) ∧
    (barred rav f d ↔ ∀ g, barred rav g d) := by
  simp [barred]
  exact ⟨fun h _ => h, fun h => h f⟩

theorem rejected_distinction (d : Nat) (f : Form) :
    (barred rav f d ∧ ¬ barred «rabbah-bar-bar-chanah» f d) ↔ f = .oral ∧ d < 30 := by
  have h₁ : «rabbah-bar-bar-chanah» ≠ rav := by decide
  have h₂ : «rabbah-bar-bar-chanah» ≠ «shmuel-(amora)» := by decide
  cases f <;> simp [barred,h₁,h₂]

theorem first_permitted (d : Nat) :
    (barred rav .written d ∧ ¬ barred «shmuel-(amora)» .oral (d + 1)) ↔ d = 29 := by
  simp [barred]
  omega

end Talmud.LoanTerm
