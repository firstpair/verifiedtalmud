import VerifiedTalmud.Catalog

/-!
# Daily prayer and Musaf

SOURCE: Mishnah Berakhot 4:3, Bavli Berakhot 28b, Yerushalmi Berakhot 4:3:1.
DISPUTE: Rabban Gamliel prescribes the full Amidah, Rabbi Yehoshua an
abridgment, and Rabbi Akiva distinguishes whether the prayer comes fluently.
MODELING: Compare the forms specified. A recommendation of the shorter form
does not imply rejection of the full prayer. Omit the wording, the number of
blessings in later practice and exceptions for particular days or conditions.

SOURCE: Mishnah Berakhot 4:7, Bavli Berakhot 30a:17–18 and Yerushalmi
Berakhot 4:6:1. The Jerusalem witness groups travel instructions differently.
The corresponding Mishnah 4:6 concerns orientation while traveling.
DISPUTE: Distinguish the two reports of Rabbi Elazar ben Azaryah's view.
The Bavli explicitly separates them where there is no local congregation.
MODELING: We ask only about a separate obligation for someone praying
alone. We assume a day on which Musaf applies and take the presence of a
local prayer assembly as given. Questions of permissibility are separate.
-/

namespace Talmud.Prayer

inductive Form
  | full | abbreviated
  deriving DecidableEq, Repr

inductive Daily
  | alwaysFull | alwaysShort | conditional
  deriving DecidableEq, Repr

def Daily.speaker : Daily → Person
  | .alwaysFull => Person.gamliel
  | .alwaysShort => Catalog.«rabbi-yehoshua-b-hananyah»
  | .conditional => Person.akiva

def Daily.form (r : Daily) (fluent : Bool) : Form :=
  match r with
  | .alwaysFull => .full
  | .alwaysShort => .abbreviated
  | .conditional => if fluent then .full else .abbreviated

/-- A query about a person outside the passage has no witness. -/
def recommends (p : Person) (fluent : Bool) (f : Form) : Prop :=
  ∃ r : Daily, r.speaker = p ∧ r.form fluent = f

/-- A reverse lookup by recommendation and fluency. -/
theorem full_iff (p : Person) (fluent : Bool) :
    recommends p fluent .full ↔
    p = Person.gamliel ∨ (p = Person.akiva ∧ fluent = true) := by
  constructor
  · rintro ⟨r, rfl, h⟩
    cases r <;> simp [Daily.form, Daily.speaker] at h ⊢
    exact Or.inr h
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact ⟨.alwaysFull, rfl, rfl⟩
    · exact ⟨.conditional, rfl, rfl⟩

theorem abbreviated_iff (p : Person) (fluent : Bool) :
    recommends p fluent .abbreviated ↔
    p = Catalog.«rabbi-yehoshua-b-hananyah» ∨ (p = Person.akiva ∧ fluent = false) := by
  constructor
  · rintro ⟨r, rfl, h⟩
    cases r <;> simp [Daily.form, Daily.speaker] at h ⊢
    exact Or.inr h
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact ⟨.alwaysShort, rfl, rfl⟩
    · exact ⟨.conditional, rfl, rfl⟩

/-- Fluency changes exactly one authority's answer. -/
theorem changes_iff_akiva (p : Person) :
    (recommends p false .abbreviated ∧ recommends p true .full) ↔
    p = Person.akiva := by
  rw [abbreviated_iff, full_iff]
  constructor
  · rintro ⟨rfl | ⟨rfl, _⟩, h⟩
    · exact absurd h (by decide)
    · rfl
  · rintro rfl
    exact ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Regardless of fluency, exactly two of the three recommend Akiva's form. -/
theorem agrees_with_akiva (p : Person) (fluent : Bool) :
    (∃ f, recommends Person.akiva fluent f ∧ recommends p fluent f) ↔
      p = Person.akiva ∨
      p = (if fluent then Person.gamliel else Catalog.«rabbi-yehoshua-b-hananyah») := by
  have forms (P : Form → Prop) : (∃ f, P f) ↔ P .full ∨ P .abbreviated := by
    constructor
    · rintro ⟨f, h⟩
      cases f
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨.full, h⟩
      · exact ⟨.abbreviated, h⟩
  rw [forms]
  have h₁ : Person.akiva ≠ Person.gamliel := by decide
  have h₂ : Person.akiva ≠ Catalog.«rabbi-yehoshua-b-hananyah» := by decide
  cases fluent <;> simp [full_iff, abbreviated_iff, h₁, h₂, or_comm]

inductive Musaf
  | communal | sages | reported
  deriving DecidableEq, Repr

/-- The Sages speak as a group. Both other routes name the same authority. -/
def Musaf.authority : Musaf → Option Person
  | .sages => none
  | .communal | .reported => some Catalog.«rabbi-elazar-b-azaryah»

def Musaf.reporter : Musaf → Option Person
  | .reported => some Person.yehuda
  | _ => none

def Musaf.owedAlone (r : Musaf) (assembly : Bool) : Bool :=
  match r with
  | .communal => false
  | .sages => true
  | .reported => !assembly

/-- A route through Rabbi Yehuda preserves the authority and changes the
answer only when the individual has no local assembly. -/
theorem reports_differ_iff (r s : Musaf)
    (ha : r.authority = some Catalog.«rabbi-elazar-b-azaryah»)
    (hr : r.reporter = none) (hs : s.reporter = some Person.yehuda) (assembly : Bool) :
    s.authority = r.authority ∧
    (r.owedAlone assembly ≠ s.owedAlone assembly ↔ assembly = false) := by
  cases r <;> cases s <;> simp [Musaf.authority, Musaf.reporter, Musaf.owedAlone] at ha hr hs ⊢

/-- The two reports can be distinguished by the individual duty alone. -/
theorem report_by_duty (r : Musaf) :
    (r.owedAlone false = true ∧ r.owedAlone true = false) ↔
      r.authority = some Catalog.«rabbi-elazar-b-azaryah» ∧
      r.reporter = some Person.yehuda := by
  cases r <;> decide

/-- An individual duty that persists with an assembly also applies without one. -/
theorem duty_mono (r : Musaf) (h : r.owedAlone true = true) :
    r.owedAlone false = true := by
  cases r <;> simp [Musaf.owedAlone] at h ⊢

end Talmud.Prayer
