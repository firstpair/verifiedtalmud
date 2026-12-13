import VerifiedTalmud.Catalog

/-!
# The two-star question, Jerusalem Talmud Berakhot 1:1

SOURCE: In the Venice and Schwab texts, Rabbi Pinchas reports Rabbi Abba
bar Pappa's three counts. Rabbi Yehudah ben Pazi's report makes two stars
night and leaves doubt between sightings. Rabbi Yose bar Bun asks what
follows if the two two-star observations must agree.

MODELING: The counts are observations of qualifying stars. Do not infer
that visibility at two separate twilights is synchronized. The harvesting
example concerns amounts belonging to the Sabbath, without adjudicating
warnings, intention, sacrifices or the legal requirements for combining acts.
-/
namespace Talmud.Twilight
open Catalog

inductive Sighting | one | two | three deriving DecidableEq
inductive Phase | day | doubtful | night deriving DecidableEq
inductive Report | threeStars | twoStars deriving DecidableEq

def authority : Report → Person
  | .threeStars => «rabbi-abba-b-pappa»
  | .twoStars => «rabbi-yehudah-b-pazi»

def phase : Report → Sighting → Phase
  | _, .one => .day
  | .threeStars, .two => .doubtful
  | _, _ => .night

/-- Only the counts named in the first report are compared. The second
report's doubt between sightings is outside this discrete domain. -/
theorem reports_differ (a b : Report) (s : Sighting)
    (ha : authority a = «rabbi-abba-b-pappa»)
    (hb : authority b = «rabbi-yehudah-b-pazi») :
    phase a s ≠ phase b s ↔ s = .two := by
  have x : a = .threeStars := by cases a <;> first | rfl | contradiction
  have y : b = .twoStars := by cases b <;> first | rfl | contradiction
  subst a; subst b; cases s <;> decide

inductive Boundary | entry | exit deriving DecidableEq
inductive Status | outside | uncertain | inside deriving DecidableEq

def status : Boundary → Phase → Status
  | _, .doubtful => .uncertain
  | .entry, .night | .exit, .day => .inside
  | _, _ => .outside

theorem uncertain_at_both_ends (s : Sighting) :
    status .entry (phase .threeStars s) = status .exit (phase .threeStars s) ↔
    s = .two := by
  cases s <;> decide

/-- The unresolved observation can be interpreted either way. -/
inductive Resolution | stillDay | alreadyNight deriving DecidableEq
def portion (atEdge : Boundary) (r : Resolution) (amount : Nat) : Nat :=
  match atEdge, r with
  | .entry, .alreadyNight | .exit, .stillDay => amount
  | _, _ => 0

/-- This isolates the consistency premise in Rabbi Yose's question. -/
theorem exactly_one_iff_same (fri sat : Resolution) :
    portion .entry fri 1 + portion .exit sat 1 = 1 ↔ fri = sat := by
  cases fri <;> cases sat <;> decide

theorem independent_readings :
    (∃ fri sat, portion .entry fri 1 + portion .exit sat 1 = 0) ∧
    (∃ fri sat, portion .entry fri 1 + portion .exit sat 1 = 2) :=
  ⟨⟨.stillDay, .alreadyNight, rfl⟩, ⟨.alreadyNight, .stillDay, rfl⟩⟩

/-- Amounts are measured in the same arbitrary integer units. -/
def gathered (fri morning sat : Nat) (start finish : Resolution) : Nat :=
  portion .entry start fri + morning + portion .exit finish sat

theorem guaranteed_threshold (fri morning sat threshold : Nat) :
    (∀ r, threshold ≤ gathered fri morning sat r r) ↔
      threshold ≤ morning + min fri sat := by
  constructor
  · intro h
    have a := h .stillDay
    have b := h .alreadyNight
    simp only [gathered, portion] at a b
    omega
  · intro h r
    cases r <;> simp only [gathered, portion] <;> omega

theorem invariant_amount (fri morning sat : Nat) :
    (∀ r s, gathered fri morning sat r r = gathered fri morning sat s s) ↔
    fri = sat := by
  constructor
  · intro h
    have e := h .stillDay .alreadyNight
    simp only [gathered, portion] at e
    omega
  · intro h r s
    cases r <;> cases s <;> simp only [gathered, portion] <;> omega

/-- One unit per half of a dried fig. -/
theorem three_halves (r : Resolution) :
    gathered 1 1 1 r r = 2 ∧ gathered 1 1 1 .stillDay .alreadyNight < 2 := by
  cases r <;> decide

end Talmud.Twilight
