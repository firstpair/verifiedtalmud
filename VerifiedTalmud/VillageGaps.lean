import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 23a:5–6, 23b:1–5, 57a:11–18 and 57b:1–14.
MODEL: One unit is a third of a cubit. One karpef is 212 units. The
three-village model tests the two gaps after projection, separately from
the actual distance between the middle and an outer village.
-/

namespace Talmud.VillageGaps
open Catalog

/-- The area comparison in 23b explains the conventional length used
    below. Use thirtieths for this comparison only. Hold all requirements
    other than area fixed. -/
def yard (sage : Person) (side : Nat) : Prop :=
  (sage = «rabbi-yehudah-b-bava» ∧ side*side ≤ 50*100*30*30) ∨
  (sage = «rabbi-akiva» ∧ side ≤ 212*10)

theorem yardGap (s : Nat) :
    (yard «rabbi-yehudah-b-bava» s ∧ ¬ yard «rabbi-akiva» s) ↔ s = 2121 := by
  simp [yard, «rabbi-yehudah-b-bava», «rabbi-akiva»]
  constructor
  · intro h
    by_cases big : 2122 ≤ s
    · have := Nat.mul_le_mul big big
      omega
    · omega
  · rintro rfl
    decide

theorem coarseAgreement (thirds : Nat) :
    yard «rabbi-yehudah-b-bava» (10*thirds) ↔ yard «rabbi-akiva» (10*thirds) := by
  constructor
  · intro h
    exact Classical.byContradiction fun k => by
      have := (yardGap _).mp ⟨h,k⟩
      omega
  · simp [yard, «rabbi-yehudah-b-bava», «rabbi-akiva»]
    intro h
    have := Nat.mul_le_mul h h
    omega

theorem largestThird (n : Nat) :
    (yard «rabbi-yehudah-b-bava» (10*n) ∧
     ¬ yard «rabbi-yehudah-b-bava» (10*(n+1))) ↔ n = 212 := by
  rw [coarseAgreement, coarseAgreement]
  simp [yard, «rabbi-yehudah-b-bava», «rabbi-akiva»]
  omega

def pair (reader : Person) (gap : Nat) : Prop :=
  (reader = «rav-huna» ∧ gap ≤ 2*212) ∨
  (reader = «rav-hiyya-b-rav» ∧ gap ≤ 212)

theorem disputedBand (g : Nat) :
    (pair «rav-huna» g ∧ ¬ pair «rav-hiyya-b-rav» g) ↔ 213 ≤ g ∧ g ≤ 424 := by
  simp [pair, «rav-huna», «rav-hiyya-b-rav»]
  omega

/-- Compare hypothetical readings of the two clauses attributed to Rabbi Meir. -/
abbrev allocation (sage : Person) (alone together : Nat) : Prop :=
  sage = «rabbi-meir» ∧ alone = 212 ∧ together = 424

theorem independentClauses :
    allocation «rabbi-meir» 212 424 ∧
    ¬ allocation «rabbi-meir» 212 212 ∧ ¬ allocation «rabbi-meir» 0 424 := by
  decide

def bridge (reader : Person) (distance left width right total : Nat) : Prop :=
  reader = «abaye» ∧ distance ≤ 6000 ∧ left ≤ 424 ∧ right ≤ 424 ∧
    left + width + right = total

def placeable (reader : Person) (distance width total : Nat) : Prop :=
  ∃ l r, bridge reader distance l width r total

theorem feasible (d w t : Nat) :
    placeable «abaye» d w t ↔ d ≤ 6000 ∧ w ≤ t ∧ t ≤ w+848 := by
  constructor
  · rintro ⟨l,r,h⟩
    unfold bridge at h
    omega
  · intro h
    refine ⟨min 424 (t-w), t-w-424, rfl, ?_⟩
    omega

theorem limitingPosition (d w l r : Nat)
    (h : bridge «abaye» d l w r (w+848)) :
    l = 424 ∧ r = 424 := by
  unfold bridge at h
  omega

theorem distanceCutoff (w t : Nat) (h : w ≤ t) (g : t ≤ w + 848) :
    placeable «abaye» 6000 w t ∧ ¬ placeable «abaye» 6001 w t := by
  rw [feasible, feasible]
  omega

def bowstring (reader : Person) (span : Nat) : Prop :=
  reader = «rav-huna» ∧ span < 12000

theorem fourThousand (w : Nat) :
    (placeable «abaye» 6000 w 12000 ∧ ¬ bowstring «rav-huna» 12000) ↔
    11152 ≤ w ∧ w ≤ 12000 := by
  rw [feasible]
  simp [bowstring]
  omega

theorem cannotSubstitute (w : Nat) (hw : w > 0) :
    placeable «abaye» 6000 w (w+848) ∧ ¬ pair «rav-huna» (w+848) ∧ 848 < w+848 := by
  rw [feasible]
  simpa [pair, «rav-huna», «rav-hiyya-b-rav»] using hw

/-- Rav Safra's apparent gap and Rava's revised endpoint at the wall. -/
def river (questioner respondent : Person) (water wall gap : Nat) : Prop :=
  questioner = «rav-safra» ∧ respondent = «rava» ∧
  424 < water ∧ wall + gap = water ∧ gap ≤ 212

theorem wallCorrection (water wall gap : Nat) (h : river «rav-safra» «rava» water wall gap) :
    212 < wall ∧ ¬ pair «rav-huna» water ∧
    pair «rav-huna» gap ∧ pair «rav-hiyya-b-rav» gap := by
  unfold river at h
  simp [pair, «rav-huna», «rav-hiyya-b-rav»]
  omega

end Talmud.VillageGaps
