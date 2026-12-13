import VerifiedTalmud.Catalog

/-!
Jerusalem Shevuot 7:4:1,7 and Bavli 47a:3–6.
Both parties are disqualified from swearing. No other proof supports
the claim. Compare only what the court collects. Amounts are counted
in half-units to avoid truncation. Keep rival transmissions separate.
-/
namespace Talmud.ReturnOath
open Catalog

inductive View | sinai | liable | divide deriving DecidableEq
open View

def collected (v : View) (amount : Nat) :=
  match v with
  | sinai => 0
  | liable => 2 * amount
  | divide => amount

/-- The first and second pairs of reports in 7:4:7 and 47a:5–6 have
    different transmitters, even where the monetary consequence agrees. -/
def report (p : Person) : Option View :=
  if p ∈ [«rav-hoshaya»,rav,«shmuel-(amora)»] then some sinai
  else if p ∈ [«rabbi-yannai»,«rabbi-abba»] then some liable else none

def recovery (p : Person) (amount : Nat) :=
  (report p).map (fun v => collected v amount)

theorem sinai_parallel (amount : Nat) :
    recovery «rav-hoshaya» amount = recovery rav amount ∧
    recovery «rav-hoshaya» amount = recovery «shmuel-(amora)» amount ∧
    recovery «rav-hoshaya» amount = some 0 := by
  exact ⟨rfl,rfl,rfl⟩

theorem liability_parallel (amount : Nat) :
    recovery «rabbi-yannai» amount = recovery «rabbi-abba» amount ∧
    recovery «rabbi-yannai» amount = some (2*amount) := by
  exact ⟨rfl,rfl⟩

theorem separate_outcomes (amount : Nat) :
    recovery «rav-hoshaya» amount = recovery «rabbi-yannai» amount ↔ amount = 0 := by
  rw [(sinai_parallel amount).2.2,(liability_parallel amount).2]
  simp; omega

theorem recover_view (a b : View) (n : Nat) (h : 0 < n) :
    collected a n = collected b n ↔ a = b := by
  cases a <;> cases b <;> simp [collected] <;> omega

theorem midpoint (n value : Nat) :
    (2 * value = collected sinai n + collected liable n) ↔ value = collected divide n := by
  simp [collected]; omega

def attribution (alternative : Bool) (speaker : Person) (returns : View) :=
  if speaker = (if alternative then «rabbi-yose-b-chalafta» else Person.meir)
  then divide else returns

theorem mishnah (v : View) (n : Nat) :
    collected (attribution false Person.meir v) n = n ∧
    collected (attribution false «rabbi-yose-b-chalafta» v) n = collected v n :=
  ⟨rfl,rfl⟩

theorem competing_attributions (v : View) (h : v ≠ divide) (n : Nat) (hn : 0 < n) :
    collected (attribution false «rabbi-yose-b-chalafta» v) n ≠
    collected (attribution true «rabbi-yose-b-chalafta» v) n := by
  change collected v n ≠ collected divide n
  exact fun eq => h ((recover_view _ _ n hn).mp eq)

theorem same_division (v : View) (n : Nat) :
    collected (attribution false Person.meir v) n =
    collected (attribution true «rabbi-yose-b-chalafta» v) n := by rfl

/-- The report of a particular ruling is deliberately independent of
    the unresolved question of the wording that Rav Nahman received. -/
def ruling (judge : Person) (n : Nat) (value : Nat) :=
  judge = «rav-nachman-b-yaakov» ∧ value = collected divide n

theorem decision_insufficient (n value : Nat) (h : ruling «rav-nachman-b-yaakov» n value)
    (v : View) :
    value = collected (attribution false Person.meir v) n ∧
    value = collected (attribution true «rabbi-yose-b-chalafta» v) n :=
  ⟨h.2,h.2⟩

theorem exact_split (n : Nat) :
    (∃ units, 2*units = collected divide n) ↔ 2 ∣ n := by
  change (∃ units, 2 * units = n) ↔ (∃ units, n = 2 * units)
  simp [eq_comm]
end Talmud.ReturnOath
