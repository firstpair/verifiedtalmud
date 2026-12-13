import VerifiedTalmud.Catalog
import VerifiedTalmud.Rain

/-!
# Endpoints in the language of vows

SOURCE: Nedarim 60a:7 and Venice Jerusalem Talmud Nedarim 8:2:1 read
עד לפני הפסח alike. In 61b:4 Rav, reported by Rabbi Hanina bar Avdimi,
reverses the attributions. Jerusalem 8:2:2 quotes the same reversal in
the school of Rabbi. Its final explanation by Rabbi Abin relocates the
dispute to פרוס הפסח, without assigning the two boundaries by name.

DISPUTE: Keep the transmitted and reversed readings separate. For Abin,
keep the pre-festival period of unspecified length, without assigning an
uncertain catalog identity to the interpreter. For rain, distinguish the
Bavli's grammatical test (62b:6–8, 63a:5) from Rabbi Yose's distinction
based on dependence on rainfall (Jerusalem 8:5:3). The latter follows
the Venice text, not the reversed alternative in some Tosefta witnesses.

MODELING: The vow has begun. Natural numbers index time in shared units.
The prohibition ends at the first permitted instant. A rainfall date,
when supplied, is the actual second rainfall. We do not calculate it
from meteorological observations. The closing comparison reuses the
three spring observations in Talmud.Rain, omitting Passover itself.
-/

namespace Talmud.VowTime

inductive Reading
  | transmitted | reversed
  deriving DecidableEq

def bound (v : Reading) (p : Person) (start stop t : Nat) : Prop :=
  (p = Catalog.«rabbi-meir» ∧ t < (if v = .transmitted then start else stop)) ∨
  (p = Catalog.«rabbi-yose-b-chalafta» ∧ t < (if v = .transmitted then stop else start))

def corrects (teacher : Person) (v : Reading) : Prop :=
  teacher = Catalog.«rav» ∧ v = .reversed

theorem disagreement (v : Reading) (a b t : Nat) (h : a ≤ b) :
    (¬ (bound v Catalog.«rabbi-meir» a b t ↔ bound v Catalog.«rabbi-yose-b-chalafta» a b t)) ↔
      a ≤ t ∧ t < b := by
  cases v <;> simp [bound, Catalog.«rabbi-meir», Catalog.«rabbi-yose-b-chalafta»] <;> omega

theorem reversal (v : Reading) (hv : corrects Catalog.«rav» v) (a b t : Nat) :
    (bound v Catalog.«rabbi-meir» a b t ↔
      bound .transmitted Catalog.«rabbi-yose-b-chalafta» a b t) ∧
    (bound v Catalog.«rabbi-yose-b-chalafta» a b t ↔
      bound .transmitted Catalog.«rabbi-meir» a b t) := by
  rw [hv.2]
  simp [bound, Catalog.«rabbi-meir», Catalog.«rabbi-yose-b-chalafta»]

theorem first_instant (v : Reading) (hv : corrects Catalog.«rav» v)
    (a b : Nat) (h : a < b) :
    bound v Catalog.«rabbi-meir» a b a ∧ ¬ bound v Catalog.«rabbi-yose-b-chalafta» a b a ∧
    ¬ bound v Catalog.«rabbi-meir» a b b := by
  rw [hv.2]
  simp [bound, Catalog.«rabbi-meir», Catalog.«rabbi-yose-b-chalafta», h]

/-- Both assignments are tested because Abin does not name the sides. -/
theorem pre_festival (v : Reading) (before start t : Nat) (h : before ≤ start) :
    (¬ bound v Catalog.«rabbi-meir» before start t ∧
     ¬ bound v Catalog.«rabbi-yose-b-chalafta» before start t) ↔ start ≤ t := by
  cases v <;> simp [bound, Catalog.«rabbi-meir», Catalog.«rabbi-yose-b-chalafta»] <;> omega

/-- The anonymous opinion as qualified by Rabbi Zeira. -/
def anonymous (interpreter : Person) (plural : Bool) (due actual t : Nat) : Prop :=
  interpreter = Catalog.«rav-zera» ∧ t < (if plural then actual else due)

def calendar (p : Person) (due t : Nat) : Prop :=
  p = Catalog.«rabban-shimon-b-gamliel-(ii)» ∧ t < due

def depends (p : Person) (needsRain : Bool) (due actual t : Nat) : Prop :=
  p = Catalog.«rabbi-yose-b-chalafta» ∧ t < (if needsRain then actual else due)

theorem grammar_gap (plural : Bool) (due actual t : Nat) :
    (¬ (anonymous Catalog.«rav-zera» plural due actual t ↔
      calendar Catalog.«rabban-shimon-b-gamliel-(ii)» due t)) ↔
      plural = true ∧ min due actual ≤ t ∧ t < max due actual := by
  cases plural <;> simp [anonymous, calendar] <;> omega

theorem dependence_gap (plural needsRain : Bool) (due actual t : Nat) :
    (¬ (anonymous Catalog.«rav-zera» plural due actual t ↔
      depends Catalog.«rabbi-yose-b-chalafta» needsRain due actual t)) ↔
      plural ≠ needsRain ∧ min due actual ≤ t ∧ t < max due actual := by
  cases plural <;> cases needsRain <;> simp [anonymous, depends] <;> omega

theorem delayed_rain (due actual : Nat) (late : due < actual) :
    depends Catalog.«rabbi-yose-b-chalafta» true due actual due ∧
    ¬ depends Catalog.«rabbi-yose-b-chalafta» false due actual due ∧
    ¬ depends Catalog.«rabbi-yose-b-chalafta» true due actual actual := by
  simp [depends, late]

/-- “Until the rains cease” uses the end of Passover or the end of Nisan. -/
def spring (p : Person) (pesachEnd nisanEnd t : Nat) : Prop :=
  (p = Catalog.«rabbi-meir» ∧ t < nisanEnd) ∨
  (p = Catalog.«rabbi-yehudah-b-ilai» ∧ t < pesachEnd)

theorem spring_interval (e n t : Nat) :
    (spring Catalog.«rabbi-meir» e n t ∧ ¬ spring Catalog.«rabbi-yehudah-b-ilai» e n t) ↔
      e ≤ t ∧ t < n := by
  simp [spring, Catalog.«rabbi-meir», Catalog.«rabbi-yehudah-b-ilai»]
  omega

def sample : Rain.Spring → Nat
  | .beforePesach => 0
  | .afterPesachInNisan => 1
  | .afterNisan => 2

theorem parallels_prayer (p : Person) (s : Rain.Spring) :
    spring p 1 2 (sample s) ↔ Rain.requestSeasonOpen p s := by
  cases s <;> simp [spring, sample, Rain.requestSeasonOpen, Person.meir, Person.yehuda,
    Catalog.«rabbi-meir», Catalog.«rabbi-yehudah-b-ilai», or_comm]

end Talmud.VowTime
