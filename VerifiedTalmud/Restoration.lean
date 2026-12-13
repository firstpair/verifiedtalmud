import VerifiedTalmud.Catalog

namespace Talmud.Restoration
open Catalog

/- SOURCE: Zevachim 61b:8–9. Abaye contrasts earlier sufficiency
with a smaller later population. MODELING: represent that challenge
by nonincreasing demand in arbitrary units. The answer distinguishes
earlier assistance from later unassisted capacity. No rate per person
or numerical measure of heavenly assistance is inferred. -/
def challenge (questioner teacher : Person) (first second : Nat) : Prop :=
  questioner = abaye ∧ teacher = «rav-yosef-b-chiyya» ∧ second ≤ first

def contrast (teacher : Person) (first second capacity aid : Nat) : Prop :=
  teacher = «rav-yosef-b-chiyya» ∧ first ≤ capacity + aid ∧ capacity < second

theorem fixed_capacity (first second capacity : Nat)
    (h : challenge abaye «rav-yosef-b-chiyya» first second) :
    ¬ contrast «rav-yosef-b-chiyya» first second capacity 0 := by
  unfold challenge at h
  unfold contrast
  omega

theorem aid_gap (first second aid : Nat)
    (h : challenge abaye «rav-yosef-b-chiyya» first second) :
    (∃ capacity, contrast «rav-yosef-b-chiyya» first second capacity aid) ↔
    0 < second ∧ first - second < aid := by
  unfold challenge at h
  constructor
  · rintro ⟨capacity, _, h₁, h₂⟩
    omega
  · intro k
    exact ⟨second-1, rfl, by omega, by omega⟩

/- SOURCE: 61b:8, 62a:2–3. Four cubits are added in each of
two perpendicular directions. Rav Yosef interprets David's statement
as allowing expansion up to sixty cubits. -/
def withinLimit (interpreter cited : Person) (side : Nat) : Prop :=
  interpreter = «rav-yosef-b-chiyya» ∧ cited = «king-david» ∧ side ≤ 60

theorem expansion_limit (side : Nat) :
    withinLimit «rav-yosef-b-chiyya» «king-david» (side + 4) ↔ side ≤ 56 := by
  simp [withinLimit]

theorem enlarged_square :
    (28+4)*(28+4) = 28*28 + 2*(4*28) + 4*4 ∧
    (32*32 - 28*28 : Nat) = 240 ∧
    withinLimit «rav-yosef-b-chiyya» «king-david» 32 ∧
    ¬ withinLimit «rav-yosef-b-chiyya» «king-david» 61 := by
  unfold withinLimit
  decide

/- SOURCE: 61b:10–11 and 62a:1. Ravin transmits Shimon ben Pazi's
report from Bar Kappara. Distinguish covering the libation cavities
from the excluded supports. The latter reading of "earth" requires
ground attachment, without a requirement of solid earth throughout. -/
def laterReading (messenger reporter teacher : Person)
    (grounded arch tunnel covers : Bool) : Prop :=
  messenger = ravin ∧ reporter = «rabbi-shimon-b-pazzi» ∧ teacher = «bar-kappara» ∧
  grounded = true ∧ arch = false ∧ tunnel = false ∧ covers = true

theorem cavities_insufficient :
    laterReading ravin «rabbi-shimon-b-pazzi» «bar-kappara» true false false true ∧
    ¬ laterReading ravin «rabbi-shimon-b-pazzi» «bar-kappara» true false true true ∧
    ¬ laterReading ravin «rabbi-shimon-b-pazzi» «bar-kappara» true true false true := by
  unfold laterReading
  decide

/-- Conditional comparison only. Let required be the least side
needed to cover the cavities under a fixed alignment. -/
theorem feasible_size (required : Nat) :
    (∃ n, 28 ≤ n ∧ withinLimit «rav-yosef-b-chiyya» «king-david» n ∧
      laterReading ravin «rabbi-shimon-b-pazzi» «bar-kappara» true false false
        (decide (required ≤ n))) ↔ required ≤ 60 := by
  simp [withinLimit, laterReading]
  constructor
  · rintro ⟨n, h⟩
    omega
  · exact fun h => ⟨60, by omega⟩

/- SOURCE: 62a:4–5. Distinct accounts of recognizing the site.
A sign is a predicate on candidate locations. Agreement about a site
is tested separately from agreement about the sign. -/
structure Evidence (α : Type) where
  vision : α → Prop
  ashes : α → Prop
  scent : α → Prop

def identifies {α : Type} (speaker : Person) (e : Evidence α) (x : α) : Prop :=
  (speaker = «rabbi-elazar-b-pedat» ∧ e.vision x) ∨
  (speaker = «rabbi-yitzhak-nappaha» ∧ e.ashes x) ∨
  (speaker = «rabbi-shmuel-b-nahmani» ∧ e.scent x)

theorem same_site {α : Type} (e : Evidence α) (x : α) :
    (identifies «rabbi-elazar-b-pedat» e x ∧ identifies «rabbi-yitzhak-nappaha» e x ∧
     identifies «rabbi-shmuel-b-nahmani» e x) ↔
    e.vision x ∧ e.ashes x ∧ e.scent x := by
  have a : «rabbi-elazar-b-pedat» ≠ «rabbi-yitzhak-nappaha» := by decide
  have b : «rabbi-elazar-b-pedat» ≠ «rabbi-shmuel-b-nahmani» := by decide
  have c : «rabbi-yitzhak-nappaha» ≠ «rabbi-shmuel-b-nahmani» := by decide
  simp [identifies, a, b, c, Ne.symm a, Ne.symm b, Ne.symm c]

theorem signs_can_differ :
    ∃ e : Evidence Bool,
      (∀ x, identifies «rabbi-yitzhak-nappaha» e x ↔ x = true) ∧
      (∀ x, identifies «rabbi-shmuel-b-nahmani» e x ↔ x = false) := by
  refine ⟨⟨fun _ => False, fun x => x = true, fun x => x = false⟩, ?_⟩
  constructor <;> intro x <;> cases x <;> unfold identifies <;> decide

/- SOURCE: 62a:6–7. Compare topics per prophet using ordinal slots
internal to each report. No cross-report personal identities are
assigned. The second report is attributed to Eliezer ben Yaakov
without choosing between the catalog's two homonyms. -/
inductive Topic where | form | site | withoutHouse | script
  deriving DecidableEq
open Topic

def reported (transmitter teacher : Person) (t : Topic) : Option (Fin 3) :=
  if transmitter = «rabbah-bar-bar-chanah» ∧ teacher = «rabbi-yochanan-b-napacha» then
    match t with
    | form => some 0
    | site => some 1
    | withoutHouse => some 2
    | script => none
  else none

def baraita : Topic → Fin 3
  | form | site => 0
  | withoutHouse => 1
  | script => 2

theorem extra_topic (t : Topic) :
    reported «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» t = none ↔ t = script := by
  cases t <;> decide

theorem bundled_topics (x y : Topic) (ne : x ≠ y) :
    (baraita x = baraita y ∧
     reported «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» x ≠
       reported «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» y) ↔
    (x = form ∧ y = site) ∨ (x = site ∧ y = form) := by
  cases x <;> cases y <;> first | contradiction | decide

theorem all_three (p : Fin 3) :
    (∃ t, reported «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» t = some p) ∧
    (∃ t, baraita t = p) := by
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨form, by decide⟩, ⟨form, by decide⟩⟩
  · exact ⟨⟨site, by decide⟩, ⟨withoutHouse, by decide⟩⟩
  · exact ⟨⟨withoutHouse, by decide⟩, ⟨script, by decide⟩⟩

end Talmud.Restoration
