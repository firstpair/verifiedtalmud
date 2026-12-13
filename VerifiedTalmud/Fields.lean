import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Kilayim 4:6 and 6:1

MODELING: Three distinct questions. How much clear width is required
between rows? What does a report about an eight-by-eight vineyard
permit? What space must be reserved beside a single vine?
Each test holds unrelated restrictions fixed.
-/

namespace Talmud.Fields
open Catalog
set_option autoImplicit false

/-- SOURCE: 4:6:1. Compare two originally planted rows with the
survivors after a middle row dries up. Widths are in common ticks. -/
def rowTest (reporter authority : Person) (lostMiddle : Bool) (cubit gap : Nat) : Prop :=
  reporter = «rabbi-eliezer-b-hyrcanus» ∧ authority = «rabbi-hananyah-b-hakhinai» ∧
    (if lostMiddle then 16 else 8) * cubit ≤ gap

theorem history_matters (cubit gap : Nat) :
    (rowTest «rabbi-eliezer-b-hyrcanus» «rabbi-hananyah-b-hakhinai» false cubit gap ∧
    ¬ rowTest «rabbi-eliezer-b-hyrcanus» «rabbi-hananyah-b-hakhinai» true cubit gap) ↔
    8 * cubit ≤ gap ∧ gap < 16 * cubit := by
  simp [rowTest]

theorem no_width_only_rule (cubit : Nat) (hc : 0 < cubit) :
    ¬ ∃ test : Nat → Prop, ∀ lost gap,
      test gap ↔ rowTest «rabbi-eliezer-b-hyrcanus» «rabbi-hananyah-b-hakhinai»
        lost cubit gap := by
  rintro ⟨test, h⟩
  have sep := (history_matters cubit (8 * cubit)).mpr ⟨Nat.le_refl _, by omega⟩
  exact sep.2 ((h true _).mp ((h false _).mpr sep.1))

/-- DISPUTE: 4:6:5. The two readings entertained for Rav Ḥiyya bar
Ashi's report both allow the seed. The inference from his surveying
the vineyard is an additional premise, supplied by the discussion. -/
structure Verdict where
  seedAllowed : Bool
  maySow : Bool
  deriving DecidableEq

def report (reporter source : Person) (v : Verdict) : Prop :=
  source = «rav» ∧ v.seedAllowed = true ∧
    ((reporter = «rabbi-yonah» ∧ v.maySow = false) ∨ reporter = «rav-chiya-b-ashi»)

theorem seed_alone_underdetermines :
    (∀ v, report «rabbi-yonah» «rav» v → report «rav-chiya-b-ashi» «rav» v) ∧
    ∃ v, report «rav-chiya-b-ashi» «rav» v ∧ ¬ report «rabbi-yonah» «rav» v := by
  constructor
  · exact fun _ h => ⟨rfl, h.2.1, Or.inr rfl⟩
  · exact ⟨⟨true, true⟩, ⟨rfl, rfl, Or.inr rfl⟩, by
      simp [report, «rabbi-yonah», «rav-chiya-b-ashi»]⟩

theorem survey_selects_reading (v : Verdict)
    (h : report «rav-chiya-b-ashi» «rav» v)
    (survey : v.maySow = true) :
    v = ⟨true, true⟩ ∧ ¬ report «rabbi-yonah» «rav» v := by
  have seed := h.2.1
  cases v
  simp_all [report, «rabbi-yonah», «rav-chiya-b-ashi»]

/-- SOURCE: 6:1:1,5. Reserve three or six handbreadths, leaving
a prescribed width w (zero tests clearance alone). The outside-the-Land rule
is applied only to this pair of positions. -/
def fits (opinion : Option Person) (breadth gap w : Nat) : Prop :=
  (opinion = some «rabbi-akiva» ∧ 3 * breadth + w ≤ gap) ∨
  (opinion = none ∧ 6 * breadth + w ≤ gap)

def practice (speaker : Person) (source : Option Person) (breadth gap w : Nat) : Prop :=
  (speaker = «rav-yehudah-b-yechezkel» ∧ source = some «rav» ∧
    fits (some «rabbi-akiva») breadth gap w) ∨
  (((speaker = «rabbi-yaakov-b-idi» ∧ source = some «rabbi-yehoshua-b-levi») ∨
    (speaker = «rabbi-yaakov-b-acha» ∧ source = none)) ∧
    ∃ opinion, fits opinion breadth gap w)

private theorem lenient (b g w : Nat) :
    (∃ opinion, fits opinion b g w) ↔ 3 * b + w ≤ g := by
  constructor
  · rintro ⟨_, (⟨_,h⟩ | ⟨_,h⟩)⟩ <;> omega
  · exact fun h => ⟨_, Or.inl ⟨rfl,h⟩⟩

theorem leniency_agrees (b g w : Nat) :
    (practice «rabbi-yaakov-b-idi» (some «rabbi-yehoshua-b-levi») b g w ↔
      practice «rav-yehudah-b-yechezkel» (some «rav») b g w) ∧
    (practice «rabbi-yaakov-b-acha» none b g w ↔
      fits (some «rabbi-akiva») b g w) := by
  simp only [practice, lenient]
  simp [fits, «rabbi-yaakov-b-idi», «rabbi-yehoshua-b-levi», «rabbi-yaakov-b-acha»,
    «rav-yehudah-b-yechezkel», «rav»]

theorem extra_strip (b g w : Nat) :
    (practice «rabbi-yaakov-b-idi» (some «rabbi-yehoshua-b-levi») b g w ∧
      ¬ fits none b g w) ↔ 3 * b + w ≤ g ∧ g < 6 * b + w := by
  simp only [practice, lenient]
  simp [fits, «rabbi-yehoshua-b-levi», «rav»]

/-- SOURCE: 6:1:1. Restrict attention to Rabbi Yoḥanan ben Nuri's
stated case with at least four cubits between vine stems and fence.
This is a domain restriction, not a ruling about narrower gaps. -/
def remainder (speaker : Person) (opinion : Option Person) (four b g w : Nat) : Prop :=
  speaker = «rabbi-yohanan-b-nuri» ∧ four ≤ g ∧ 0 < w ∧ fits opinion b g w

theorem strip_after_reserving_space (four b g : Nat) (wide : four ≤ g)
    (units : 6 * b < four) :
    ∃ w, remainder «rabbi-yohanan-b-nuri» none four b g w ∧
      remainder «rabbi-yohanan-b-nuri» (some «rabbi-akiva») four b g (w + 3*b) ∧
      (∀ wider, w < wider → ¬ remainder «rabbi-yohanan-b-nuri» none four b g wider) ∧
      ∀ larger, w + 3*b < larger →
        ¬ remainder «rabbi-yohanan-b-nuri» (some «rabbi-akiva») four b g larger := by
  refine ⟨g - 6*b, ?_⟩
  simp [remainder, fits, wide]
  grind

end Talmud.Fields
