import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Peah 1:2 and 3:6

Two separate questions. How much produce is set aside for the poor
from an obligated field? How small a plot can incur the obligation?
We keep the Jerusalem witness, including its names, distinct from the
standalone Mishnah. The calculations are conditional on the models below.
-/

namespace Talmud.Peah

/-! ## Jerusalem Talmud Peah 1:2:1–2 -/

/-- SOURCE: אין פוחתין לפיאה מששים. MODELING: measure the crop and
the gift in the same indivisible units. Compare by cross multiplication.
This tests a minimum, without prescribing the ultimate gift. -/
def meetsMinimum (crop gift : Nat) : Prop := crop ≤ 60 * gift

theorem least_whole_gift (crop gift : Nat) :
    meetsMinimum crop gift ↔ (crop + 59) / 60 ≤ gift := by
  unfold meetsMinimum
  omega

/-- DISPUTE: the two opposite cases in the discussion at 1:2:2.
The anonymous teaching follows the field in the first case and the
number of poor people in the second. Rabbi Shimon reverses the choice.
The text then objects to his reading by citing the Mishnah. -/
inductive Situation
  | largeFieldFewPoor | smallFieldManyPoor

inductive Basis
  | field | poor
  deriving DecidableEq

inductive Reading
  | anonymous | lenient
  deriving DecidableEq

def speaker : Reading → Option Person
  | .anonymous => none
  | .lenient => some Catalog.«shimon-bar-yochai»

def basis : Reading → Situation → Basis
  | .anonymous, .largeFieldFewPoor | .lenient, .smallFieldManyPoor => .field
  | .anonymous, .smallFieldManyPoor | .lenient, .largeFieldFewPoor => .poor

/-- MODELING: inputs are proposed gifts in units of produce. Never compare
field area with a head count. No numeric recommendations are in the text.
Hold the Mishnah's third factor (הענוה, with variant readings) fixed. -/
structure Assessment where
  crop : Nat
  fieldGift : Nat
  poorGift : Nat
  fieldBound : fieldGift ≤ crop
  poorBound : poorGift ≤ crop

def ordered (c : Situation) (a : Assessment) : Prop :=
  match c with
  | .largeFieldFewPoor => a.poorGift ≤ a.fieldGift
  | .smallFieldManyPoor => a.fieldGift ≤ a.poorGift

def target (r : Reading) (c : Situation) (a : Assessment) : Nat :=
  match basis r c with
  | .field => a.fieldGift
  | .poor => a.poorGift

/-- MODELING: apply the same one-sixtieth floor to both proposals. The
passage does not decide how Rabbi Shimon would combine these conditions. -/
def enough (r : Reading) (c : Situation) (a : Assessment) (gift : Nat) : Prop :=
  gift ≤ a.crop ∧ meetsMinimum a.crop gift ∧ target r c a ≤ gift

theorem leniency (r : Reading) (hr : speaker r = some Catalog.«shimon-bar-yochai»)
    (c : Situation) (a : Assessment) (h : ordered c a) (gift : Nat)
    (ok : enough .anonymous c a gift) : enough r c a gift := by
  cases r
  · contradiction
  · refine ⟨ok.1, ok.2.1, Nat.le_trans ?_ ok.2.2⟩
    cases c <;> exact h

/-- A real difference in the recommendations disappears if the shared
minimum is high enough to cover the larger one. -/
theorem separating_gift_iff (r : Reading) (hr : speaker r = some Catalog.«shimon-bar-yochai»)
    (c : Situation) (a : Assessment) :
    (∃ gift, enough r c a gift ∧ ¬ enough .anonymous c a gift) ↔
      target .lenient c a < target .anonymous c a ∧
      (a.crop + 59) / 60 < target .anonymous c a := by
  have named : r = .lenient := by cases r <;> first | rfl | contradiction
  subst r
  constructor
  · rintro ⟨gift, ⟨cap, minimum, lower⟩, no⟩
    have upper : gift < target .anonymous c a :=
      Nat.lt_of_not_ge (fun h => no ⟨cap, minimum, h⟩)
    exact ⟨Nat.lt_of_le_of_lt lower upper,
      Nat.lt_of_le_of_lt ((least_whole_gift _ _).mp minimum) upper⟩
  · rintro ⟨lower, minimum⟩
    have cap : target .anonymous c a ≤ a.crop := by
      cases c
      · exact a.fieldBound
      · exact a.poorBound
    let g := max (target .lenient c a) ((a.crop + 59) / 60)
    refine ⟨g, ⟨?_, (least_whole_gift _ _).mpr ?_, ?_⟩, fun no => ?_⟩
    · unfold g; omega
    · exact Nat.le_max_right _ _
    · exact Nat.le_max_left _ _
    · have := no.2.2
      unfold g at *
      omega

/-! ## Jerusalem Talmud Peah 3:6:1–2 -/

/-- SOURCE: the Jerusalem text names רבי יהושע בן בתירה for the last
criterion and says practice follows him. We do not substitute the name
Judah found in another witness. The four views remain separate. -/
inductive Test
  | seedArea | yieldVolume | patch | twoCuts
  deriving DecidableEq

def authority : Test → Person
  | .seedArea => Catalog.«rabbi-eliezer-b-hyrcanus»
  | .yieldVolume => Catalog.«rabbi-yehoshua-b-hananyah»
  | .patch => Catalog.«rabbi-tarfon»
  | .twoCuts => Catalog.«rabbi-yehoshua-ben-beteira»

/-- MODELING: compare normalized quantities in common volume units.
Use the capacity to accommodate a six-by-six patch, without assuming
a conversion between handbreadths and seed area. Each ordinary cut
requires one full handful in light of כדרך הקוצרים and Psalms 129:7. -/
structure Scale where
  seah : Nat
  handful : Nat
  positiveSeah : 0 < seah
  positiveHandful : 0 < handful

structure Plot where
  betRova : Bool
  fitsPatch : Bool
  volume : Nat

def liable (s : Scale) (p : Plot) : Test → Prop
  | .seedArea => p.betRova = true
  | .yieldVolume => 2 * s.seah ≤ p.volume
  | .patch => p.fitsPatch = true
  | .twoCuts => 2 * s.handful ≤ p.volume

def underRule (who : Person) (s : Scale) (p : Plot) : Prop :=
  ∃ t : Test, authority t = who ∧ liable s p t

theorem area_tests (s : Scale) (p : Plot) :
    (underRule Person.eliezer s p ↔ p.betRova = true) ∧
    (underRule Person.tarfon s p ↔ p.fitsPatch = true) := by
  constructor
  · constructor
    · rintro ⟨t, h, ok⟩
      cases t <;> first | contradiction | exact ok
    · exact fun h => ⟨.seedArea, rfl, h⟩
  · constructor
    · rintro ⟨t, h, ok⟩
      cases t <;> first | contradiction | exact ok
    · exact fun h => ⟨.patch, rfl, h⟩

theorem yield_tests (s : Scale) (p : Plot) :
    (underRule Catalog.«rabbi-yehoshua-b-hananyah» s p ↔ 2 * s.seah ≤ p.volume) ∧
    (underRule Catalog.«rabbi-yehoshua-ben-beteira» s p ↔ 2 * s.handful ≤ p.volume) := by
  constructor
  · constructor
    · rintro ⟨t, h, ok⟩
      cases t <;> first | contradiction | exact ok
    · exact fun h => ⟨.yieldVolume, rfl, h⟩
  · constructor
    · rintro ⟨t, h, ok⟩
      cases t <;> first | contradiction | exact ok
    · exact fun h => ⟨.twoCuts, rfl, h⟩

theorem yield_implies_two_cuts (s : Scale) (h : s.handful ≤ s.seah) (p : Plot)
    (ok : underRule Catalog.«rabbi-yehoshua-b-hananyah» s p) :
    underRule Catalog.«rabbi-yehoshua-ben-beteira» s p := by
  rw [(yield_tests s p).1] at ok
  rw [(yield_tests s p).2]
  omega

theorem two_cuts_without_two_seah (s : Scale) (p : Plot) :
    (underRule Catalog.«rabbi-yehoshua-ben-beteira» s p ∧
      ¬ underRule Catalog.«rabbi-yehoshua-b-hananyah» s p) ↔
    2 * s.handful ≤ p.volume ∧ p.volume < 2 * s.seah := by
  rw [(yield_tests s p).1, (yield_tests s p).2]
  omega

/-- A positive amount can be taken twice without providing two ordinary
handfuls. This separates the two readings discussed in the Gemara. -/
theorem small_cut_counterexample (s : Scale) (h : 1 < s.handful) (p : Plot) :
    ∃ q : Plot, 2 ≤ q.volume ∧ q.volume < 2 * s.handful ∧ q.betRova = p.betRova ∧ q.fitsPatch = p.fitsPatch ∧
      ¬ underRule Catalog.«rabbi-yehoshua-ben-beteira» s q := by
  have lt : 2 < 2 * s.handful := by omega
  refine ⟨{p with volume := 2}, Nat.le_refl 2, lt, rfl, rfl, ?_⟩
  rw [(yield_tests _ _).2]
  exact Nat.not_le_of_gt lt

end Talmud.Peah
