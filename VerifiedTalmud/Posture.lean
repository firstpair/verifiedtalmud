import VerifiedTalmud.Catalog

/-!
# Posture at Shema, Mishnah Berakhot 1:3 and Bavli Berakhot 10b:37–41, 11a:15–23

DISPUTE: Beit Shammai reads Deuteronomy 6:7 as specifying postures.
Beit Hillel reads the words about lying down and rising as specifying times.
These are schools, not personal rulings by their founders.
MODELING: separate the posture in which a person may already be, the change
that students might see, and whether following a school counts as fulfillment.
The dangers in Tarfon's account and the severity of the rebuke are not a
measure of validity. We do not decide the dispute or model penalties.
-/

namespace Talmud.Posture
open Catalog

inductive School | beitShammai | beitHillel
  deriving DecidableEq, Repr
inductive Period | evening | morning
  deriving DecidableEq, Repr

/-- The ordinary positions in 11a:15. Work can accompany different positions
and is omitted, as are questions of concentration while walking. -/
inductive Position | standing | sitting | reclining | walking
  deriving DecidableEq, Repr

def prescribed : Period → Position
  | .evening => .reclining
  | .morning => .standing

/-- Can a person already in this position recite without changing it? -/
def mayRemain : School → Period → Position → Prop
  | .beitHillel, _, _ => True
  | .beitShammai, t, p => p = prescribed t

/-- The schools agree on the option to stay in exactly one position per period. -/
theorem common_position_iff (t : Period) (p : Position) :
    (∀ s, mayRemain s t p) ↔ p = prescribed t := by
  refine ⟨fun h => h .beitShammai, fun h s => ?_⟩
  cases s
  · exact h
  · trivial

theorem no_common_position_both_times :
    ¬ ∃ p, ∀ t s, mayRemain s t p := by
  rintro ⟨p, h⟩
  have evening : p = .reclining := h .evening .beitShammai
  have morning : p = .standing := h .morning .beitShammai
  exact Position.noConfusion (evening.symm.trans morning)

/-- A posture that works unchanged at both times cannot identify a time
of day under Beit Hillel's reading. -/
theorem same_position_both_times (s : School) :
    (∃ p, ∀ t, mayRemain s t p) ↔ s = .beitHillel := by
  constructor
  · rintro ⟨p, h⟩
    cases s with
    | beitHillel => rfl
    | beitShammai =>
      apply False.elim
      apply no_common_position_both_times
      exact ⟨p, fun t => (common_position_iff t p).mpr (h t)⟩
  · rintro rfl
    exact ⟨.walking, fun _ => trivial⟩

/-- SOURCE: Tarfon says he reclined on the road specifically to follow Beit
Shammai. The evening is inferred from their rule, not asserted by the story. -/
def tarfonReport (person : Person) (s : School) (p : Position) : Prop :=
  person = .tarfon ∧ s = .beitShammai ∧ p = .reclining

theorem tarfon_period (t : Period) :
    (∃ s p, tarfonReport Person.tarfon s p ∧ mayRemain s t p) ↔ t = .evening := by
  constructor
  · rintro ⟨s, p, ⟨_, rfl, rfl⟩, h⟩
    change Position.reclining = prescribed t at h
    cases t <;> first | rfl | contradiction
  · rintro rfl
    exact ⟨.beitShammai, .reclining, ⟨rfl, rfl, rfl⟩, rfl⟩

theorem tarfon_posture_shared (s : School) (p : Position)
    (h : tarfonReport Person.tarfon s p) :
    ∀ school, mayRemain school .evening p :=
  (common_position_iff .evening p).mpr h.2.2

/-- SOURCE: 11a:15–18 distinguishes an upright person who reclines when
Shema begins from someone already reclining. Upright need not mean standing. -/
inductive Inclination | upright | reclined
  deriving DecidableEq, Repr

def observed (person : Person) (before after : Inclination) : Prop :=
  (person = «rabbi-elazar-b-azaryah» ∧ before = .upright ∧ after = .reclined) ∨
  (person = «rabbi-yishmael-b-elisha» ∧ before = .reclined ∧ after = .upright)

example : observed «rabbi-elazar-b-azaryah» .upright .reclined ∧
    observed «rabbi-yishmael-b-elisha» .reclined .upright :=
  ⟨Or.inl ⟨rfl, rfl, rfl⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩

/-- Only the movement identified in the passage as a possible source of
misunderstanding. Whether an observer actually drew an inference is unknown. -/
def couldMislead (before after : Inclination) : Prop :=
  before = .upright ∧ after = .reclined

theorem witnesses_differ (person : Person) (before after : Inclination)
    (h : observed person before after) :
    couldMislead before after ↔ person = «rabbi-elazar-b-azaryah» := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  · exact iff_of_false (fun h => by have := h.1; contradiction) (by decide)

theorem opposite_movements (a b c d : Inclination)
    (h : observed «rabbi-elazar-b-azaryah» a b)
    (k : observed «rabbi-yishmael-b-elisha» c d) :
    couldMislead a b ∧ ¬ couldMislead c d :=
  ⟨(witnesses_differ _ _ _ h).mpr rfl, fun hx =>
    (by decide : «rabbi-yishmael-b-elisha» ≠ «rabbi-elazar-b-azaryah»)
      ((witnesses_differ _ _ _ k).mp hx)⟩

theorem final_position_insufficient :
    ¬ ∃ test : Inclination → Prop, ∀ before after, test after ↔ couldMislead before after := by
  rintro ⟨test, h⟩
  have yes := (h .upright .reclined).mpr ⟨rfl, rfl⟩
  have absurdity := ((h .reclined .reclined).mp yes).1
  contradiction

/-- DISPUTE: 11a:19–20 records Rav Yechezkel's ruling for both schools.
Rav Yosef addresses the case of following Beit Shammai. Absence of a verdict
here does not imply invalidity. -/
def verdict (teacher : Person) (s : School) : Option Bool :=
  if teacher = «rav-yechezkel» then some true
  else if teacher = «rav-yosef-b-chiyya» ∧ s = .beitShammai then some false
  else none

theorem validity_dispute (s : School) :
    (verdict «rav-yechezkel» s = some true ∧
     verdict «rav-yosef-b-chiyya» s = some false) ↔ s = .beitShammai := by
  cases s <;> decide

theorem tarfon_case_comparison (s : School) (p : Position)
    (h : tarfonReport Person.tarfon s p) :
    (∀ school, mayRemain school .evening p) ∧
    verdict «rav-yechezkel» s = some true ∧ verdict «rav-yosef-b-chiyya» s = some false :=
  ⟨tarfon_posture_shared s p h, (validity_dispute s).mpr h.2.1⟩

end Talmud.Posture
