import VerifiedTalmud.Catalog

/-!
# The shofar sequences, Mishnah Rosh Hashanah 4:9 and Bavli 33b–34a

SOURCE: Each group has its own opening and closing tekiah. Extending a
closing blast to twice its length earns only one. The abstract middle call
counts once in the Mishnah even when realized by two kinds of sound.
MODELING: Count each shevarim trio as a single component, likewise the
whole series of short cries. We test complete, separate groups. No shared
endpoints, partial groups, or credit across a group boundary. Minimum
counts below refer only to this model, without a ruling about practice.
-/

namespace Talmud.Shofar
open Catalog

/-- Abaye compares corresponding blasts across the three groups (33b:8).
Assume uniform lengths in integer ticks for each kind of blast. -/
def collectiveMeasure (speaker : Person) (straight cry : Nat) : Prop :=
  speaker = abaye ∧ 3 * straight = 3 * cry

theorem abaye_per_group (straight cry : Nat) :
    collectiveMeasure abaye straight cry ↔ straight = cry := by
  simp [collectiveMeasure]
  omega

theorem abaye_excludes_triple (cry : Nat) (positive : 0 < cry) :
    ¬ collectiveMeasure abaye (3 * cry) cry := by
  rw [abaye_per_group]
  omega

inductive Sound where
  | tekiah | shevarim | teruah
  deriving DecidableEq

/-- DISPUTE: 33b:9–10 distinguishes sighs from sobs. The final two
possibilities arise in 34a:22–23, which sets the last one aside. -/
inductive Cry where
  | sighs | sobs | combined | reversed
  deriving DecidableEq

open Cry Sound

def sounds : Cry → List Sound
  | sighs => [tekiah, shevarim, tekiah]
  | sobs => [tekiah, teruah, tekiah]
  | combined => [tekiah, shevarim, teruah, tekiah]
  | reversed => [tekiah, teruah, shevarim, tekiah]

/-- The innovation reported at Caesarea. -/
def instituted (speaker : Person) (group : List Sound) : Prop :=
  speaker = «rabbi-abahu» ∧ group = [tekiah, shevarim, teruah, tekiah]

/-- The reading each objection asks the Gemara to consider. Neither
objector is assumed to have settled the meaning of the cry. -/
def objection (speaker : Person) (reading : Cry) : Prop :=
  (speaker = «rav-avira» ∧ reading = sobs) ∨
  (speaker = «ravina-(i)» ∧ reading = sighs)

theorem avira_interruption (group : List Sound) (reading : Cry)
    (h : instituted «rabbi-abahu» group) (o : objection «rav-avira» reading) :
    group ≠ sounds reading ∧ group.erase shevarim = sounds reading := by
  rcases o with ⟨_, rfl⟩ | ⟨bad, _⟩
  · rw [h.2]
    decide
  · contradiction

theorem ravina_interruption (group : List Sound) (reading : Cry)
    (h : instituted «rabbi-abahu» group) (o : objection «ravina-(i)» reading) :
    group ≠ sounds reading ∧ group.erase teruah = sounds reading := by
  rcases o with ⟨bad, _⟩ | ⟨_, rfl⟩
  · contradiction
  · rw [h.2]
    decide

/-- Tally complete groups with exactly the required component sequence. -/
def tally (reading : Cry) : List Cry → Nat
  | [] => 0
  | g :: gs => (if sounds g = sounds reading then 1 else 0) + tally reading gs

def components : List Cry → Nat
  | [] => 0
  | g :: gs => (sounds g).length + components gs

/-- Every group consumes two distinct straight blasts and a middle call. -/
def positions (plan : List Cry) : Nat := 3 * plan.length

theorem mishnah_nine (x y z : Cry) : positions [x,y,z] = 9 := rfl

theorem no_double_credit (n : Nat) (plan : List Cry) (h : plan.length = n + 2) :
    2 * (n + 2) - 1 + (n + 2) < positions plan := by
  unfold positions
  omega

theorem accounting (plan : List Cry) :
    components plan = 3 * tally sighs plan + 3 * tally sobs plan +
      4 * tally combined plan + 4 * tally reversed plan := by
  induction plan with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp [components, tally, sounds] <;> omega

/-- The two objections and the Caesarea innovation specify the three
cases retained in the discussion. -/
def covers (n : Nat) (plan : List Cry) : Prop :=
  n ≤ tally sighs plan ∧ n ≤ tally sobs plan ∧ n ≤ tally combined plan

theorem three_tests (n : Nat) (plan : List Cry) :
    covers n plan ↔ ∀ c, instituted «rabbi-abahu» (sounds c) ∨
        objection «rav-avira» c ∨ objection «ravina-(i)» c → n ≤ tally c plan := by
  constructor
  · rintro ⟨hs, ht, hc⟩ c h
    cases c with
    | sighs => exact hs
    | sobs => exact ht
    | combined => exact hc
    | reversed =>
      rcases h with ⟨_, h⟩ | (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩) <;> contradiction
  · intro h
    exact ⟨h sighs (.inr (.inr (.inr ⟨rfl, rfl⟩))),
           h sobs (.inr (.inl (.inl ⟨rfl, rfl⟩))),
           h combined (.inl ⟨rfl, rfl⟩)⟩

theorem lower_bound (n : Nat) (plan : List Cry) (h : covers n plan) :
    10 * n + 4 * tally reversed plan ≤ components plan := by
  rw [accounting]
  unfold covers at h
  omega

theorem equality_case (n : Nat) (plan : List Cry) (h : covers n plan) :
    components plan = 10 * n ↔
      tally sighs plan = n ∧ tally sobs plan = n ∧
      tally combined plan = n ∧ tally reversed plan = 0 := by
  rw [accounting]
  unfold covers at h
  omega

/-- A witness for the count. No order between groups is inferred. -/
def examplePlan (n : Nat) : List Cry :=
  List.replicate n combined ++ List.replicate n sobs ++ List.replicate n sighs

private theorem tally_append (c : Cry) (xs ys : List Cry) :
    tally c (xs ++ ys) = tally c xs + tally c ys := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => simp [tally, ih, Nat.add_assoc]

private theorem tally_repeat (c g : Cry) (n : Nat) :
    tally c (List.replicate n g) = if sounds g = sounds c then n else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [List.replicate_succ, tally, ih]
    split <;> omega

theorem attainable (n : Nat) :
    covers n (examplePlan n) ∧ components (examplePlan n) = 10 * n := by
  rw [accounting]
  simp [covers, examplePlan, tally_append, tally_repeat, sounds]
  omega

theorem thirty_components :
    covers 3 (examplePlan 3) ∧ components (examplePlan 3) = 30 ∧
    ∀ plan, covers 3 plan → 30 ≤ components plan := by
  refine ⟨(attainable 3).1, (attainable 3).2, ?_⟩
  intro plan h
  have := lower_bound 3 plan h
  omega

end Talmud.Shofar
