import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Sheviit 10:3

MODELING: separately test the recorded date, the effect of correcting
a predated loan note, and the land condition for writing a prozbol.
Days are ordered indices. Other validity requirements are held fixed.
-/

namespace Talmud.Release
open Catalog
set_option autoImplicit false

inductive Document where
  | prozbol | note

/-- SOURCE: 10:3:1–2. The two date errors have opposite effects.
For a prozbol consider which loans already exist. For a note consider
which later transfers of land might be subject to collection.
Include equality as a convention on this discrete date scale. -/
def reaches : Document → Nat → Nat → Prop
  | .prozbol, date, loan => loan ≤ date
  | .note, date, sale => date ≤ sale

def timely : Document → Nat → Nat → Prop
  | .prozbol, actual, stated => stated ≤ actual
  | .note, actual, stated => actual ≤ stated

theorem no_extra_reach (kind : Document) (actual stated : Nat) :
    timely kind actual stated ↔
      ∀ day, reaches kind stated day → reaches kind actual day := by
  cases kind <;> simp only [timely, reaches]
  · exact ⟨fun h _ hd => Nat.le_trans hd h, fun h => h _ (Nat.le_refl _)⟩
  · exact ⟨fun h _ hd => Nat.le_trans h hd, fun h => h _ (Nat.le_refl _)⟩

theorem shared_safe_date (actual stated : Nat) :
    (timely .prozbol actual stated ∧ timely .note actual stated) ↔
    actual = stated := by
  simp [timely]
  omega

/-- SOURCE: 10:3:3. A statement of what was signed is distinguished
from a blanket denial. A report by the signatories is modeled as an
affirmed alternative date. No proof of forgery is assumed. -/
def correction (reporter source : Person) (statement : Option Nat) (stated : Nat) : Prop :=
  reporter = «rabbi-shimon-b-abba» ∧ source = «rabbi-yochanan-b-napacha» ∧
  ∃ actual, statement = some actual ∧ stated < actual

theorem denial_not_correction (stated : Nat) :
    (∃ day, correction «rabbi-shimon-b-abba» «rabbi-yochanan-b-napacha»
      (some day) stated) ∧
    ¬ correction «rabbi-shimon-b-abba» «rabbi-yochanan-b-napacha» none stated := by
  exact ⟨⟨stated+1,rfl,rfl,_,rfl,Nat.lt_succ_self _⟩,
    fun ⟨_,_,_,bad,_⟩ => by cases bad⟩

/-- DISPUTE: 10:3:4. Consider only a predated loan document.
Rabbi Yoḥanan invalidates it, Reish Lakish counts from writing.
The baraita about a prozbol in the same passage is a separate challenge. -/
def correctedReach (judge : Person) (actual stated sale : Nat) : Prop :=
  stated < actual ∧ judge = «rabbi-shimon-b-lakish» ∧ reaches .note actual sale

theorem effect_of_correction (actual stated sale : Nat)
    (h : correction «rabbi-shimon-b-abba» «rabbi-yochanan-b-napacha» (some actual) stated) :
    (correctedReach «rabbi-shimon-b-lakish» actual stated sale ∧
      ¬ correctedReach «rabbi-yochanan-b-napacha» actual stated sale) ↔ actual ≤ sale := by
  simp [correction] at h
  simp [correctedReach, reaches, h, «rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»]

theorem both_exclude_intervening_sale (actual stated sale : Nat)
    (early : stated ≤ sale) (late : sale < actual) :
    reaches .note stated sale ∧
    ¬ correctedReach «rabbi-shimon-b-lakish» actual stated sale ∧
    ¬ correctedReach «rabbi-yochanan-b-napacha» actual stated sale := by
  exact ⟨early,fun h => Nat.not_le.mpr late h.2.2,fun h => Nat.not_le.mpr late h.2.2⟩

/-- DISPUTE: 10:3:6. Abstract from third-party rights. These are
qualifying holdings, not mere access to another person's field. -/
def land (judge : Person) (creditor debtor : Bool) : Prop :=
  (judge = «rav» ∧ creditor = true ∧ debtor = true) ∨
  (judge = «rabbi-yochanan-b-napacha» ∧ (creditor = true ∨ debtor = true))

theorem land_disagreement (c d : Bool) :
    (land «rabbi-yochanan-b-napacha» c d ∧ ¬ land «rav» c d) ↔ c ≠ d := by
  cases c <;> cases d <;> simp [land, «rav», «rabbi-yochanan-b-napacha»]

/-- SOURCE: 10:3:1,9. An attached hive, a hive on two supports,
and one resting directly on the ground without attachment. -/
inductive Hive where
  | attached | raised | resting
  deriving DecidableEq

def counts (judge : Option Person) (h : Hive) : Bool :=
  decide (h = .attached ∨ (h = .resting ∧ judge = some «rabbi-eliezer-b-hyrcanus»))

/-- MODELING: combine the two issues as independent tests, with
the hive as the debtor's sole possible qualifying property. -/
theorem hive_pivotal_rav (c : Bool) (h : Hive) :
    (land «rav» c (counts (some «rabbi-eliezer-b-hyrcanus») h) ∧
      ¬ land «rav» c (counts none h)) ↔ h = .resting ∧ c = true := by
  cases h <;> cases c <;> simp [land, counts, «rav», «rabbi-yochanan-b-napacha»]

theorem hive_pivotal_yohanan (c : Bool) (h : Hive) :
    (land «rabbi-yochanan-b-napacha» c (counts (some «rabbi-eliezer-b-hyrcanus») h) ∧
      ¬ land «rabbi-yochanan-b-napacha» c (counts none h)) ↔ h = .resting ∧ c = false := by
  cases h <;> cases c <;> simp [land, counts, «rav», «rabbi-yochanan-b-napacha»]

end Talmud.Release
