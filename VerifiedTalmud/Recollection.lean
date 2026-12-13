import VerifiedTalmud.Catalog

namespace Talmud.Recollection
open Catalog

/- SOURCE: Temurah 16a:3–5. The amora Shmuel transmits the
count. The biblical Samuel is one of the four people questioned.
Keep their roles and the two scriptural responses distinct. -/
inductive Basis where | heaven | commandments
  deriving DecidableEq
open Basis

def respondents : Basis → List Person
  | heaven => [joshua, pinchas]
  | commandments => [«samuel-(prophet)», elazar]

theorem separate_answers (p : Person) (h : p ∈ respondents heaven) :
    p ∉ respondents commandments := by
  simp [respondents] at h
  rcases h with rfl | rfl <;> decide

theorem two_samuels :
    «samuel-(prophet)» ∈ respondents commandments ∧
    «shmuel-(amora)» ∉ respondents commandments ++ respondents heaven ∧
    (respondents commandments ++ respondents heaven).Nodup := by decide

/- SOURCE: 16a:3,6,8–9. Distinct reports and kinds of count.
The nearest antecedent for Abbahu's "restored them" is the baraita's
1,700 inferences, analogies and scribal details. No inclusion in
the 3,000 is given. MODELING: for comparison only, allow an arbitrary
overlap if entries can be counted on a common basis. -/
def forgotten (reporter source subject : Person) (n : Nat) : Prop :=
  reporter = «rav-yehudah-b-yechezkel» ∧ source = «shmuel-(amora)» ∧
    subject = moses ∧ n = 3000

def restored (reporter scholar : Person) (n : Nat) : Prop :=
  reporter = «rabbi-abahu» ∧ scholar = othniel ∧ n = 1700

def possibleRemainder (lost recovered left : Nat) : Prop :=
  ∃ overlap, overlap ≤ recovered ∧ left + overlap = lost

theorem remainder_range (lost recovered left : Nat)
    (h : forgotten «rav-yehudah-b-yechezkel» «shmuel-(amora)» moses lost)
    (k : restored «rabbi-abahu» othniel recovered) :
    possibleRemainder lost recovered left ↔ 1300 ≤ left ∧ left ≤ 3000 := by
  unfold forgotten at h
  unfold restored at k
  constructor
  · rintro ⟨n, h₁, h₂⟩
    omega
  · intro hl
    exact ⟨3000-left, by omega, by omega⟩

theorem full_overlap_needed (lost recovered overlap : Nat)
    (h : forgotten «rav-yehudah-b-yechezkel» «shmuel-(amora)» moses lost)
    (k : restored «rabbi-abahu» othniel recovered) :
    lost - overlap = 1300 ↔ overlap = recovered := by
  unfold forgotten at h
  unfold restored at k
  omega

theorem not_determined (lost recovered : Nat)
    (h : forgotten «rav-yehudah-b-yechezkel» «shmuel-(amora)» moses lost)
    (k : restored «rabbi-abahu» othniel recovered) :
    possibleRemainder lost recovered 1300 ∧ possibleRemainder lost recovered 3000 := by
  rw [remainder_range _ _ _ h k, remainder_range _ _ _ h k]
  decide

def personal (reporter source student : Person) (lost doubts : Nat) :=
  reporter = «rav-yehudah-b-yechezkel» ∧ source = rav ∧ student = joshua ∧
    lost = 300 ∧ doubts = 700

theorem category_difference (n d : Nat)
    (h : personal «rav-yehudah-b-yechezkel» rav joshua n d) :
    d = n + 400 ∧ n+d = 1000 ∧
    ¬ forgotten «rav-yehudah-b-yechezkel» «shmuel-(amora)» moses (n+d) := by
  rcases h with ⟨_, _, _, rfl, rfl⟩
  unfold forgotten
  decide

/- SOURCE: 16a:9–14. An interpretation assigns referents to the
catalog keys. Equality here is local to the argument. No global
identities are imposed. Father and stepfather are separate roles.
No guess about the catalog entry for "Judah, brother of Simeon". -/
abbrev Reading := Person → Nat

def kinship (speaker : Person) (who father step : Reading) : Prop :=
  speaker = rava ∧ who caleb = who «caleb-b-hesron» ∧
    father «caleb-b-hesron» = who hezron ∧ step caleb = who kenaz ∧
    father othniel = who kenaz ∧ who hezron ≠ who kenaz ∧
    ∀ p q, who p = who q → father p = father q

theorem different_fathers (who father step : Reading) (h : kinship rava who father step) :
    father caleb ≠ father othniel ∧ step caleb = father othniel := by
  obtain ⟨_, eq, f, st, o, ne, ext⟩ := h
  rw [ext _ _ eq, f, o, st]
  exact ⟨ne, rfl⟩

theorem conflation_fails (who father step : Reading) (h : kinship rava who father step) :
    father caleb ≠ step caleb := by
  obtain ⟨f, s⟩ := different_fathers _ _ _ h
  exact fun e => f (e.trans s)

theorem consistent_reading :
    ∃ who father step, kinship rava who father step ∧
      [who caleb, who othniel, who hezron, who kenaz].Nodup := by
  let who : Reading := fun p =>
    if p = hezron then 1 else if p = othniel then 2 else if p = kenaz then 3 else 0
  let dad := fun i : Nat => if i = 2 then 3 else 1
  refine ⟨who, fun p => dad (who p), fun _ => 3,
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun _ _ h => congrArg dad h⟩, ?_⟩ <;> decide +revert

/-- Transfer a relationship within the baraita's identification,
leaving the two catalog records intact. -/
theorem shared_referent (who : Reading) (married : Nat → Nat → Prop)
    (alias : who othniel = who yavets) (pair : married (who achsah) (who othniel)) :
    married (who achsah) (who yavets) ∧ othniel ≠ yavets := by
  exact ⟨alias ▸ pair, by decide⟩

/- SOURCE: 16a:15–18. Compare five petitions before the final
narrative response. The first interpretation is anonymous. -/
inductive Petition where | blessing | border | hand | evil | pain
  deriving DecidableEq
inductive Sense where
  | torah | students | memory | peers | study | fertility | children | trade | health
  deriving DecidableEq
open Petition Sense

def first : Petition → Sense
  | blessing => torah | border => students | hand => memory | evil => peers | pain => study

def second : Petition → Sense
  | blessing => fertility | border => children | hand => trade | evil => health | pain => study

def interpretation (speaker subject : Person) (p : Petition) (meaning : Sense) :=
  speaker = rabi ∧ subject = yavets ∧ second p = meaning

theorem only_shared_petition (p : Petition) :
    interpretation rabi yavets p (first p) ↔ p = pain := by
  cases p <;> unfold interpretation <;> decide

theorem even_reordered (p q : Petition) :
    interpretation rabi yavets p (first q) ↔ p = pain ∧ q = pain := by
  cases p <;> cases q <;> unfold interpretation <;> decide

end Talmud.Recollection
