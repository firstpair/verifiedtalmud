import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Orlah 3:4–6

SOURCE: the local Hebrew witness says באחד ומאתים, one plus two
hundred. We compare 200 permitted measures to each prohibited
measure, keeping the total distinct from the permitted quantity.
The separate report about 150 jars is also found in Terumot 4:7:7.
-/

namespace Talmud.Orlah
open Catalog

/-! ## Intact objects, Orlah 3:4:1 and 3:5:1 -/

/-- MODELING: equal units of the relevant commodity. Exclude cases
in which the prohibited portion can be identified. No taste test. -/
def enough (bad ordinary : Nat) : Prop :=
  0 < bad ∧ 200 * bad ≤ ordinary

inductive Kind
  | walnut | badanPomegranate | sealedJar | beet | cabbage | greekGourd
  | householdLoaf | fenugreekBundle
  deriving DecidableEq

/-- DISPUTE: restrict the comparison to the six and seven item lists.
Rabbi Meir's counted-items rule has two readings in 3:4:3. The passage
leaves which of Rabbi Yohanan and Resh Lakish holds each one unnamed.
We use only their common Mishnah example of fenugreek below. -/
inductive ListRule
  | six | seven

def speaker : ListRule → Option Person
  | .six => none
  | .seven => some «rabbi-akiva»

def protectedItem (r : ListRule) (k : Kind) : Prop :=
  k ≠ .fenugreekBundle ∧ (k ≠ .householdLoaf ∨ r = .seven)

def canLiftIntact (r : ListRule) (k : Kind) (bad ordinary : Nat) : Prop :=
  enough bad ordinary ∧ ¬ protectedItem r k

theorem seventh_item (r : ListRule) (named : speaker r = some «rabbi-akiva»)
    (k : Kind) (bad ordinary : Nat) :
    (canLiftIntact .six k bad ordinary ∧ ¬ canLiftIntact r k bad ordinary) ↔
    k = .householdLoaf ∧ enough bad ordinary := by
  cases r
  · contradiction
  · cases k <;> simp [canLiftIntact, protectedItem]

/-- SOURCE: 3:6:5 identifies the broken-loaf clause by assuming
that loss of intact status makes a difference for this item. -/
theorem identify_loaf_rule (r : ListRule) (bad ordinary : Nat) (size : enough bad ordinary) :
    ¬ canLiftIntact r .householdLoaf bad ordinary ↔ speaker r = some «rabbi-akiva» := by
  cases r <;> simp [canLiftIntact, protectedItem, size, speaker]

/-- Only for an intact mixture of the bundles in 3:4:1. -/
def liftBundles (p : Person) (bad ordinary : Nat) : Prop :=
  if p = «rabbi-meir» then False
  else p = «rabbi-akiva» ∧ canLiftIntact .seven .fenugreekBundle bad ordinary

theorem bundle_gap (bad total : Nat) (pos : 0 < bad) :
    (liftBundles «rabbi-akiva» bad (total - bad) ∧
      ¬ liftBundles «rabbi-meir» bad (total - bad)) ↔ 201 * bad ≤ total := by
  simp [liftBundles, canLiftIntact, protectedItem, enough,
    show «rabbi-akiva» ≠ «rabbi-meir» by decide]
  omega

/-! ## Nuts broken after mixing, Orlah 3:6:1–2 -/

/-- DISPUTE: Rabbi Meir extends the penalty to accidental breakage,
Rabbi Yehuda imposes no further penalty, and Rabbi Yose distinguishes
intentional breakage. These are retrospective rulings only. -/
inductive Penalty
  | always | never | intentional

def authority : Penalty → Person
  | .always => «rabbi-meir»
  | .never => «rabbi-yehudah-b-ilai»
  | .intentional => «rabbi-yose-b-chalafta»

def afterBreak (r : Penalty) (deliberate : Bool) (bad ordinary : Nat) : Prop :=
  enough bad ordinary ∧ (r = .never ∨ (r = .intentional ∧ deliberate = false))

theorem intent_matters_iff (r : Penalty) (bad ordinary : Nat) :
    (afterBreak r false bad ordinary ∧ ¬ afterBreak r true bad ordinary) ↔
      authority r = «rabbi-yose-b-chalafta» ∧ enough bad ordinary := by
  cases r <;> simp [afterBreak, authority,
    show «rabbi-meir» ≠ «rabbi-yose-b-chalafta» by decide,
    show «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» by decide]

theorem any_quantity_iff (r : Penalty) (deliberate : Bool) (bad : Nat) (pos : 0 < bad) :
    (∃ ordinary, afterBreak r deliberate bad ordinary) ↔
      authority r = «rabbi-yehudah-b-ilai» ∨
      (authority r = «rabbi-yose-b-chalafta» ∧ deliberate = false) := by
  have possible : enough bad (200 * bad) := ⟨pos, Nat.le_refl _⟩
  have h : (∃ ordinary, afterBreak r deliberate bad ordinary) ↔
      (r = .never ∨ (r = .intentional ∧ deliberate = false)) :=
    ⟨fun ⟨_, a⟩ => a.2, fun h => ⟨200 * bad, possible, h⟩⟩
  rw [h]
  cases r <;> cases deliberate <;> simp [authority] <;> decide

theorem strictest_alone (r : Penalty) (bad ordinary : Nat) (size : enough bad ordinary) :
    (∀ deliberate, ¬ afterBreak r deliberate bad ordinary) ↔
      authority r = «rabbi-meir» := by
  cases r <;> simp [afterBreak, size, authority] <;> decide

/-! ## The 150 jars, Orlah 3:6:3 and Terumot 4:7:7 -/

/-- SOURCE: Resh Lakish in Rabbi Hoshaiah's name reports 100 permitted
and 50 forbidden. The remaining jars become permitted upon opening.
MODELING: treat the latter transition individually, with no loss
or addition of jars. No general threshold is inferred from this case. -/
def jarReport (reporter teacher : Person) (later permitted withheld : Nat) : Prop :=
  reporter = «rabbi-shimon-b-lakish» ∧ teacher = «rabbi-oshaya» ∧
  later ≤ 50 ∧ permitted = 100 + later ∧ withheld = 50 - later

theorem possible_splits (permitted withheld : Nat) :
    (∃ later, jarReport «rabbi-shimon-b-lakish» «rabbi-oshaya» later permitted withheld) ↔
    permitted + withheld = 150 ∧ 100 ≤ permitted := by
  simp only [jarReport, eq_self, true_and]
  constructor
  · rintro ⟨n, a, b, c⟩
    omega
  · rintro ⟨a, b⟩
    exact ⟨permitted - 100, by omega, by omega, by omega⟩

/-- SOURCE: Rabbi Zeira reads לכשיפתחו as a consequence if opened,
without granting permission to initiate opening for that purpose.
MODELING: a plan records jars deliberately opened to secure release. -/
def observes (p : Person) (planned : Nat) : Prop := p = «rav-zera» ∧ planned = 0

theorem release_without_initiating (target independent : Nat) (bound : independent ≤ 50) :
    (∃ planned left, jarReport «rabbi-shimon-b-lakish» «rabbi-oshaya»
      (planned + independent) target left ∧ observes «rav-zera» planned) ↔
      target = 100 + independent := by
  simp [jarReport, observes, bound]

theorem report_does_not_authorize :
    jarReport «rabbi-shimon-b-lakish» «rabbi-oshaya» 50 150 0 ∧
      ¬ observes «rav-zera» 50 := by
  simp [jarReport, observes]

end Talmud.Orlah
