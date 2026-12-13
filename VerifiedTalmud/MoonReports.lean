import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 24b:14–25a:14, Jerusalem Rosh Hashanah 2:6–8.
DISPUTE: separate the evaluation of testimony from the force of
an authorized proclamation. Leave an unrecorded verdict unspecified.
-/
namespace Talmud.MoonReports
open Catalog

inductive Incident | opposite | missing deriving DecidableEq
open Incident

def verdict (p : Person) (i : Incident) : Option Bool :=
  if p = «rabban-gamliel» then some true
  else match i with
    | opposite => if p = «rabbi-yohanan-b-nuri» then some false else none
    | missing => if p = «rabbi-dosa-b-harkinas» ∨ p = «rabbi-yehoshua-b-hananyah»
        then some false else none

def conflicts (p q : Person) (i : Incident) :=
  verdict p i = some true ∧ verdict q i = some false

theorem separate_objections (i : Incident) :
    (conflicts «rabban-gamliel» «rabbi-yohanan-b-nuri» i ↔ i = opposite) ∧
    (conflicts «rabban-gamliel» «rabbi-dosa-b-harkinas» i ↔ i = missing) := by
  cases i <;> unfold conflicts <;> decide

theorem simultaneous_dissent (i : Incident) :
    conflicts «rabban-gamliel» «rabbi-yehoshua-b-hananyah» i ↔
    conflicts «rabban-gamliel» «rabbi-dosa-b-harkinas» i := by
  cases i <;> unfold conflicts <;> decide

/-- The two directions of the baraita quoted after Rabbi Simlai. -/
def excludes (reporter subject : Person) (oldMoon newMoon : Prop) :=
  reporter = «rabbi-simlai» ∧ subject = «rabbi-yohanan-b-nuri» ∧ (oldMoon → ¬newMoon)

theorem reverse_exclusion (morning evening : Prop) :
    excludes «rabbi-simlai» «rabbi-yohanan-b-nuri» morning evening ↔
    (evening → ¬morning) := by
  simp only [excludes, true_and, eq_self]
  exact ⟨fun h e m => h m e, fun h m e => h e m⟩

/- MODELING: a date is an index on one common time line. Binding
means the festival is determined by the proclaimed month. -/
def tenth (start : Nat) := start + 9
def authoritative (authority court : Person) (declared observed : Nat) :=
  (authority = «rabbi-akiva» ∨ authority = «rabbi-dosa-b-harkinas») ∧
  court = «rabban-gamliel» ∧ observed = tenth declared

theorem binding_without_agreement (d : Nat) :
    conflicts «rabban-gamliel» «rabbi-dosa-b-harkinas» missing ∧
    ∃ day, authoritative «rabbi-dosa-b-harkinas» «rabban-gamliel» d day ∧
           authoritative «rabbi-akiva» «rabban-gamliel» d day ∧
           ∀ other, authoritative «rabbi-akiva» «rabban-gamliel» d other → other = day := by
  exact ⟨by unfold conflicts; decide, tenth d, ⟨.inr rfl,rfl,rfl⟩,
          ⟨.inl rfl,rfl,rfl⟩, fun _ h => h.2.2⟩

def visit (p : Person) (privateStart day : Nat) :=
  p = «rabbi-yehoshua-b-hananyah» ∧ day = tenth privateStart

theorem private_count (official personal date : Nat)
    (v : visit «rabbi-yehoshua-b-hananyah» personal date) :
    authoritative «rabbi-akiva» «rabban-gamliel» official date ↔ personal = official := by
  simp [authoritative, v.2, tenth]

theorem day_apart (official d v : Nat)
    (h : authoritative «rabbi-akiva» «rabban-gamliel» official d)
    (k : visit «rabbi-yehoshua-b-hananyah» (official + 1) v) :
    d + 1 = v ∧ ¬ authoritative «rabbi-akiva» «rabban-gamliel» official v := by
  simp [authoritative, h.2, k.2, tenth]

/- Jerusalem 2:7:2. The premise concerns a completed declaration.
A prior rule covers no witnesses, but says nothing about later exposure. -/
inductive Evidence | absent | discredited | accepted deriving DecidableEq
open Evidence
def known (p : Person) (valid : Evidence → Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ valid absent
def added (p : Person) (valid : Evidence → Prop) :=
  p = «rabbi-akiva» ∧ valid discredited

theorem new_information :
    ∃ v, known «rabbi-yose-b-chalafta» v ∧ v accepted ∧ ¬added «rabbi-akiva» v := by
  exact ⟨fun e => e ≠ discredited, ⟨rfl, by decide⟩, by decide, fun h => h.2 rfl⟩

theorem complete_cases (v : Evidence → Prop) (ok : v accepted)
    (k : known «rabbi-yose-b-chalafta» v) :
    added «rabbi-akiva» v ↔ ∀ e, v e := by
  constructor
  · intro a e
    cases e
    · exact k.2
    · exact a.2
    · exact ok
  · exact fun all => ⟨rfl, all discredited⟩

/- MODELING: the report gives endpoints, not a numerical threshold.
Even a monotone threshold assumption would not identify one. -/
def compatible (p : Person) (hold : Nat → Prop) :=
  p = «rabbi-akiva» ∧ ¬hold 1 ∧ (∀ n, 40 ≤ n → hold n)

theorem threshold_bounds (t : Nat) :
    compatible «rabbi-akiva» (fun pairs => t ≤ pairs) ↔ 2 ≤ t ∧ t ≤ 40 := by
  simp only [compatible, eq_self, true_and]
  constructor
  · rintro ⟨h,k⟩
    have := k 40 (by decide)
    omega
  · rintro ⟨a,b⟩
    exact ⟨by omega, fun _ _ => by omega⟩

theorem undecided_middle (n : Nat) (lo : 2 ≤ n) (hi : n < 40) :
    ∃ f g, compatible «rabbi-akiva» f ∧ compatible «rabbi-akiva» g ∧ f n ∧ ¬g n := by
  exact ⟨fun x => 2 ≤ x, fun x => 40 ≤ x, (threshold_bounds 2).mpr (by decide),
    (threshold_bounds 40).mpr (by decide), lo, by omega⟩

end Talmud.MoonReports
