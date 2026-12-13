import VerifiedTalmud.Catalog

/-!
# Inferences about Abraham

SOURCE: Nedarim 32a:17–18 distinguishes Rabbi Ami bar Abba's comparison
of Eliezer to the entire group from another reading of 318 as a name.
The next teaching interprets עקב as an interval within a life of 175 years
(Genesis 25:7). At 32b:1 the Hebrew reads Rami bar Abba for the name
change, whereas Goldschmidt prints R. Ami b. Abba. We leave this attribution
open. At 32b:6–8 the account of Shem distinguishes holding priesthood
personally from the source of a hereditary grant.

MODELING: Numerical readings are tested as arithmetic, not as historical
evidence. For age three assume an unbroken final period of observance.
The priesthood model distinguishes a grant from biological ancestry.
For Yoma 28b:9–10 we test the scope of the inference from the seven
commandments and circumcision. The last example has a variant attribution
to Rav or Rav Ashi. We do not choose between them.
-/

namespace Talmud.Patriarchs
open Catalog

/-- Ordinary letter values for the spellings used here. Reject unknown letters. -/
def letter : Char → Option Nat
  | 'א' => some 1
  | 'ב' => some 2
  | 'ה' => some 5
  | 'ז' => some 7
  | 'י' => some 10
  | 'ל' => some 30
  | 'ם' => some 40
  | 'ע' => some 70
  | 'ק' => some 100
  | 'ר' => some 200
  | _ => none

def number (word : String) : Option Nat := (word.toList.mapM letter).map List.sum

def spelling (p : Person) : Option String :=
  if p = eliezer then some "אליעזר" else if p = abraham then some "אברהם" else none

def accountsFor (p : Person) (n : Nat) := (spelling p).bind number = some n

theorem numerical_reading (n : Nat) :
    accountsFor eliezer n ↔ n = 318 := by
  change some 318 = some n ↔ _
  simp [eq_comm]

/-- The conventional headcount reading and the numerical reading assign
the same numeral to different counts of people. -/
def compatible (p : Person) (numeral people : Nat) : Prop :=
  people = numeral ∨ (accountsFor p numeral ∧ people = 1)

theorem ambiguous_count (p : Person) (n : Nat) :
    (∃ x y, compatible p n x ∧ compatible p n y ∧ x ≠ y) ↔
      accountsFor p n ∧ n ≠ 1 := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    unfold compatible at *
    grind
  · rintro ⟨hv,h⟩
    exact ⟨n,1,Or.inl rfl,Or.inr ⟨hv,rfl⟩,h⟩

theorem eliezer_alternatives (people : Nat) :
    compatible eliezer 318 people ↔ people = 318 ∨ people = 1 := by
  simp [compatible, numerical_reading]

def years (p : Person) (start span : Nat) : Prop :=
  p = abraham ∧ start + span = 175 ∧ number "עקב" = some span

theorem recognition (start span : Nat) :
    years abraham start span ↔ start = 3 ∧ span = 172 := by
  change (abraham = abraham ∧ start + span = 175 ∧ some 172 = some span) ↔ _
  simp
  omega

theorem interrupted_count (start gap : Nat) :
    (∃ span, years abraham (start + gap) span) ↔ start + gap = 3 := by
  simp [recognition]

theorem name_change (extra : Nat) :
    (∃ n, number "אברם" = some n ∧ accountsFor abraham (n + extra)) ↔ extra = 5 := by
  change (∃ n, some 243 = some n ∧ some 248 = some (n + extra)) ↔ _
  simp
  omega

/-- Two catalog labels can refer to one individual in a given reading. -/
def transfer {α : Type} (ref : Person → α) (office grant : α → Prop) : Prop :=
  ref shem = ref melchizedek ∧ office (ref melchizedek) ∧
    ¬ grant (ref shem) ∧ grant (ref abraham)

theorem distinct_grantee {α : Type} (ref : Person → α) (office grant : α → Prop)
    (h : transfer ref office grant) :
    ref abraham ≠ ref melchizedek ∧
      (office (ref shem) ∧ ¬ grant (ref melchizedek)) := by
  unfold transfer at h
  grind

theorem personal_not_hereditary {α : Type} (ref : Person → α) (office grant : α → Prop)
    (h : transfer ref office grant) :
    ¬ (∀ x, office x → grant x) := by
  intro rule
  exact (distinct_grantee ref office grant h).2.2 (rule _ h.2.1)

/-- Four distinguishable requirements suffice to test the logic. The
seven Noahide obligations are grouped into one collective requirement. -/
inductive Duty
  | seven | circumcision | furtherWritten | eruv
  deriving DecidableEq

def limited (p : Person) (keeps : Duty → Prop) : Prop :=
  p = abraham ∧ keeps .seven ∧ keeps .circumcision

def proposal (teacher subject : Person) (keeps : Duty → Prop) : Prop :=
  teacher = rav ∧ subject = abraham ∧ ∀ d, keeps d

theorem seven_only_excluded (keeps : Duty → Prop) (h : limited abraham keeps) :
    ¬ (∀ d, keeps d → d = .seven) := by
  intro only
  have := only _ h.2.2
  contradiction

theorem more_not_all :
    ∃ keeps, limited abraham keeps ∧ keeps .furtherWritten ∧ ¬ proposal rav abraham keeps := by
  refine ⟨fun d => d ≠ .eruv, ⟨rfl, by decide, by decide⟩, by decide, ?_⟩
  intro h
  exact h.2.2 .eruv rfl

end Talmud.Patriarchs
