import VerifiedTalmud.Catalog

/-!
# Calendar boundaries in Mishnah Rosh Hashanah 1:1

MODELING: A date belongs to a Nisan-to-Adar cycle numbered from zero.
Months are numbered from Nisan. Callers supply real dates. This fragment
uses only their order, without computing month lengths, intercalation or
the time of day. Year labels compare dates within a rule. We omit details
of eligibility for tithing, the festival order and agricultural exceptions.
-/

namespace Talmud.NewYear

structure Date where
  cycle : Nat
  month : Nat
  day : Nat
  monthRange : 1 ≤ month ∧ month ≤ 13 := by decide
  dayRange : 1 ≤ day ∧ day ≤ 30 := by decide

/-- SOURCE: first of Nisan, first of Elul, first of Tishrei, and either
the first or fifteenth of Shevat. The boundary itself starts the new year. -/
inductive Boundary
  | nisan | elul | tishrei | firstShevat | midShevat
  deriving DecidableEq

def year (d : Date) : Boundary → Nat
  | .nisan => d.cycle + 1
  | .elul => if d.month ≥ 6 then d.cycle + 1 else d.cycle
  | .tishrei => if d.month ≥ 7 then d.cycle + 1 else d.cycle
  | .firstShevat => if d.month ≥ 11 then d.cycle + 1 else d.cycle
  | .midShevat =>
    if d.month > 11 ∨ (d.month = 11 ∧ d.day ≥ 15) then d.cycle + 1 else d.cycle

/-- The count for kings rolls over before the count for ordinary years.
Their cycle labels differ exactly through the end of Elul. -/
theorem kings_and_years (d : Date) :
    year d .nisan = year d .tishrei + 1 ↔ d.month < 7 := by
  simp only [year]
  split <;> omega

/-- DISPUTE: Mishnah Rosh Hashanah 1:1 names Rabbi Elazar and Rabbi Shimon.
Bavli Rosh Hashanah 7b:7 identifies the anonymous Elul rule with Rabbi Meir.
The slugs follow the Sefaria entity links on the Mishnah and the Gemara. -/
def animalYear (p : Person) (d : Date) : Option Nat :=
  if p = Catalog.«rabbi-meir» then some (year d .elul)
  else if p = Catalog.«rabbi-elazar-b-shamua» ∨ p = Catalog.«shimon-bar-yochai» then
    some (year d .tishrei)
  else none

theorem elul_iff (d : Date) (p : Person)
    (hp : p = Catalog.«rabbi-elazar-b-shamua» ∨ p = Catalog.«shimon-bar-yochai») :
    animalYear Person.meir d ≠ animalYear p d ↔ d.month = 6 := by
  have hne : p ≠ Catalog.«rabbi-meir» := by rcases hp with rfl | rfl <;> decide
  have hm : animalYear Person.meir d = some (year d .elul) := rfl
  rw [hm, animalYear, ite_eq_right hne, ite_eq_left hp]
  simp only [year, ne_eq, Option.some.injEq]
  split <;> split <;> omega

/-- Either side of Elul can yield agreement on one rule alone. No single
rule always allows more birth dates to be grouped together. -/
theorem grouping_reversal (c : Nat) :
    let av : Date := { cycle := c, month := 5, day := 29 }
    let elul : Date := { cycle := c, month := 6, day := 1 }
    let tishrei : Date := { cycle := c, month := 7, day := 1 }
    animalYear Person.meir av ≠ animalYear Person.meir elul ∧
    animalYear Catalog.«rabbi-elazar-b-shamua» av = animalYear Catalog.«rabbi-elazar-b-shamua» elul ∧
    animalYear Person.meir elul = animalYear Person.meir tishrei ∧
    animalYear Catalog.«shimon-bar-yochai» elul ≠ animalYear Catalog.«shimon-bar-yochai» tishrei := by
  exact ⟨fun h => Nat.ne_of_lt (Nat.lt_succ_self c) (Option.some.inj h),
    rfl, rfl, fun h => Nat.ne_of_lt (Nat.lt_succ_self c) (Option.some.inj h)⟩

/-- SOURCE: Mishnah Bekhorot 9:5. MODELING: separate Elul births within
each Tishrei year, so successive Eluls are never pooled together. -/
def separateElul (p : Person) (a b : Date) : Prop :=
  p = Catalog.«shimon-b-azzai» ∧ year a .tishrei = year b .tishrei ∧
    (a.month = 6 ↔ b.month = 6)

theorem ben_azzai_intersection (a b : Date) :
    separateElul Catalog.«shimon-b-azzai» a b ↔
    animalYear Person.meir a = animalYear Person.meir b ∧
    animalYear Catalog.«shimon-bar-yochai» a = animalYear Catalog.«shimon-bar-yochai» b := by
  change (_ = _ ∧ _ ∧ _) ↔
    some (year a .elul) = some (year b .elul) ∧
    some (year a .tishrei) = some (year b .tishrei)
  simp only [year, Option.some.injEq, true_and]
  split <;> split <;> split <;> split <;> omega

/-- The schools are collective positions on the year for tree fruit. -/
inductive School
  | beitShammai | beitHillel

def fruitYear (d : Date) : School → Nat
  | .beitShammai => year d .firstShevat
  | .beitHillel => year d .midShevat

theorem fruit_disagreement (d : Date) :
    fruitYear d .beitShammai ≠ fruitYear d .beitHillel ↔
    d.month = 11 ∧ d.day < 15 := by
  simp only [fruitYear, year]
  split <;> split <;> omega

/-- SOURCE: Rosh Hashanah 2a:7–2b:2. Count from actual accession, even
for the last day before Nisan. Apply only to observations during the reign
of a king using the Nisan reckoning. -/
def regnalYear (accession observation : Date) : Nat :=
  year observation .nisan - year accession .nisan + 1

theorem adar_accession (c : Nat) :
    let adar : Date := { cycle := c, month := 12, day := 29 }
    let nisan : Date := { cycle := c + 1, month := 1, day := 1 }
    regnalYear adar nisan = 2 ∧ regnalYear nisan nisan = 1 := by
  simp only [regnalYear, year]
  omega

/-- SOURCE: Rabbi Yohanan compares Solomon's fourth year with year 480
from the Exodus in I Kings 6:1 (Rosh Hashanah 2b:7). Treat alignment of
the two counts as a premise of the calculation. -/
def synchronism (teacher king : Person) (accession building : Date) : Prop :=
  teacher = Catalog.«rabbi-yochanan-b-napacha» ∧ king = Catalog.«king-solomon» ∧
  year building .nisan = 480 ∧ regnalYear accession building = 4

example : ∃ a b, synchronism Catalog.«rabbi-yochanan-b-napacha» Catalog.«king-solomon» a b :=
  ⟨{ cycle := 476, month := 1, day := 1 }, { cycle := 479, month := 2, day := 1 },
    rfl, rfl, rfl, by simp [regnalYear, year]⟩

theorem solomon_accession (a b : Date)
    (h : synchronism Catalog.«rabbi-yochanan-b-napacha» Catalog.«king-solomon» a b) :
    year a .nisan = 477 := by
  obtain ⟨_, _, hb, ha⟩ := h
  unfold regnalYear at ha
  omega

/-- SOURCE: Rosh Hashanah 2b:9–13. Accept the shared year 40 and that
Aaron's death preceded Moses' address. MODELING: use month numbers 5
and 11 and allow either year boundary as a candidate. -/
def sameFortieth (b : Boundary) (death address : Person) (a m : Date) : Prop :=
  death = Catalog.«aaron» ∧ address = Catalog.«moses» ∧
  a.month = 5 ∧ m.month = 11 ∧ a.cycle ≤ m.cycle ∧ year a b = 40 ∧ year m b = 40

theorem tishrei_excluded :
    (∃ a m, sameFortieth .nisan Catalog.«aaron» Catalog.«moses» a m) ∧
    ¬ ∃ a m, sameFortieth .tishrei Catalog.«aaron» Catalog.«moses» a m := by
  constructor
  · exact ⟨{ cycle := 39, month := 5, day := 1 }, { cycle := 39, month := 11, day := 1 },
      rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl⟩
  · rintro ⟨a, m, _, _, ha, hm, order, ya, ym⟩
    simp [year, ha, hm] at ya ym
    omega

end Talmud.NewYear
