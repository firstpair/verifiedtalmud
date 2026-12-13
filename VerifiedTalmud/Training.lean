import VerifiedTalmud.Catalog

namespace Talmud.Training
open Catalog

/- SOURCE: Chullin 24a:11–15. Training starts at 25 and wilderness
service at 30. Model completed years. The conclusions about progress
are reported textual arguments, with no empirical prediction. -/
def apprentice (age : Nat) := 25 ≤ age ∧ age < 30
def wilderness (age : Nat) := 30 ≤ age ∧ age < 50

theorem consecutive (age : Nat) :
    (apprentice age ∨ wilderness age ↔ 25 ≤ age ∧ age < 50) ∧
    ¬ (apprentice age ∧ wilderness age) := by
  unfold apprentice wilderness
  omega

/-- Daniel is the example cited by Yose. The five-year inference
uses the difference in ages derived for the Levites. -/
def period (speaker cited : Option Person) (years : Nat) : Prop :=
  (speaker = none ∧ cited = none ∧ years = 30 - 25) ∨
  (speaker = some «rabbi-yose-b-chalafta» ∧ cited = some daniel ∧ years = 3)

def elapsed (speaker cited : Option Person) (years : Nat) :=
  ∃ n, period speaker cited n ∧ n ≤ years

theorem disputed_years (years : Nat) :
    (elapsed (some «rabbi-yose-b-chalafta») (some daniel) years ∧
     ¬ elapsed none none years) ↔ years = 3 ∨ years = 4 := by
  simp [elapsed, period]
  omega

theorem remaining_training (age : Nat) (h : apprentice age) :
    elapsed (some «rabbi-yose-b-chalafta») (some daniel) (age-25) ↔
      age = 28 ∨ age = 29 := by
  unfold apprentice at h
  simp [elapsed, period]
  omega

/- The objections in 24a:14 distinguish the difficulty of the two
subjects. Keep the cited periods fixed and vary the ordinary one.
This tests whether the examples force a single ordinary period. -/
inductive Subject where | chaldean | service | ordinary
  deriving DecidableEq
open Subject

def examples (rule : Subject → Nat) :=
  period (some «rabbi-yose-b-chalafta») (some daniel) (rule chaldean) ∧
  period none none (rule service)

theorem underdetermined :
    ∃ p q, examples p ∧ examples q ∧
      p ordinary = p service ∧ q ordinary = q chaldean ∧
      p ordinary ≠ q ordinary := by
  refine ⟨fun x => if x = chaldean then 3 else 5,
    fun x => if x = service then 5 else 3, ?_⟩
  unfold examples period
  decide

/- SOURCE: 24a:15–24b:1. Test just the Levite age and voice
conditions, with all independent qualifications supplied. -/
def permanent (interpreter : Person) (voice : Bool) : Prop :=
  interpreter = «rabbi-yose-b-chalafta» ∧ voice = true

theorem older_singer (age : Nat) (voice : Bool) (h : 30 ≤ age) :
    (permanent «rabbi-yose-b-chalafta» voice ∧ ¬ wilderness age) ↔
      50 ≤ age ∧ voice = true := by
  cases voice <;> simp [permanent, wilderness] <;> omega

theorem opposite_examples :
    (wilderness 40 ∧ ¬ permanent «rabbi-yose-b-chalafta» false) ∧
    (¬ wilderness 50 ∧ permanent «rabbi-yose-b-chalafta» true) := by
  unfold wilderness permanent
  decide

/- SOURCE: Chullin 24b:5–9, the priestly service. Model maturity
as an independent premise, holding all other tests fixed. The
baraita in 24b:8 distinguishes validity from admission. The next
paragraph transmits two attributions of that distinction.
Rabbi Elazar is quoted without a patronymic, so no personal
identification is assumed for the speaker of the baraita. -/
def admitted (age : Nat) (mature : Bool) := mature = true ∧ 20 ≤ age

def baraita (age : Nat) (mature valid allowed : Bool) : Prop :=
  valid = mature ∧
  (allowed = true ↔ admitted age mature)

theorem admission_gap (age : Nat) (mature valid allowed : Bool)
    (h : baraita age mature valid allowed) :
    (valid = true ∧ allowed = false) ↔ mature = true ∧ age < 20 := by
  simp [baraita, admitted] at h
  cases mature <;> cases allowed <;> simp_all <;> omega

inductive Version where | first | second
  deriving DecidableEq
open Version

/-- The first version assigns the baraita to Rabbi. The second
assigns it to the Rabbis and gives Rabbi a rabbinic disqualification. -/
def accepted (speaker : Person) (v : Version) (age : Nat) (mature : Bool) : Prop :=
  speaker = rabi ∧ mature = true ∧ (v = first ∨ 20 ≤ age)

theorem disagreement (age : Nat) (mature : Bool) :
    (accepted rabi first age mature ∧ ¬ accepted rabi second age mature) ↔
    mature = true ∧ age < 20 := by
  cases mature <;> simp [accepted]

theorem matches_second (age : Nat) (mature valid allowed : Bool)
    (h : baraita age mature valid allowed) :
    (accepted rabi first age mature ↔ valid = true) ∧
    (accepted rabi second age mature ↔ allowed = true) := by
  simp [baraita, admitted] at h
  simp [accepted, h.1, h.2]

theorem age_boundary :
    (accepted rabi first 19 true ∧ ¬ accepted rabi second 19 true) ∧
    (accepted rabi first 20 true ∧ accepted rabi second 20 true) := by
  unfold accepted
  decide

end Talmud.Training
