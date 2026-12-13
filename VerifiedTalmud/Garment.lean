/-!
# Dividing a contested garment

SOURCE: Mishnah Bava Metzia 1:1. Two people hold a garment. If each claims
the whole, each receives half. If one claims the whole and the other half,
the first receives three quarters and the second one quarter. Each swears to
own at least the amount received. These cases have no named speaker.

The opening Mishnah in Bavli Bava Metzia 2a:1–2 (Goldschmidt) and Yerushalmi
Bava Metzia 1:1:1 (Schwab) gives the same shares. This comparison concerns
the two outcomes only. The discussion about acquisition in the Bavli and
that about evidence and oaths in the Yerushalmi are outside this model.

MODELING: Assume joint possession and completion of the prescribed oaths.
Measure the garment and claims in whole units of value, and the awards in
half-units so that splitting an odd quantity is exact. Generalize from the
two cases by assigning each side what the other concedes and splitting the
remainder equally. Arbitrary partial claims are a mathematical extension.
-/

namespace Talmud.BavaMetzia.Garment

/-- Neither party claims more than the whole, and all of it is claimed. -/
structure Covered (total left right : Nat) : Prop where
  left_le : left ≤ total
  right_le : right ≤ total
  covers : total ≤ left + right

/-- First party's award in half-units. Exchange the claims for the second. -/
def award (total own other : Nat) : Nat :=
  2 * (total - other) + (own + other - total)

/-- The awards exhaust the value of the garment. -/
theorem conservation {total a b : Nat} (h : Covered total a b) :
    award total a b + award total b a = 2 * total := by
  cases h
  unfold award
  omega

/-- Each award lies between the conceded amount and the party's claim. -/
theorem bounds {total a b : Nat} (h : Covered total a b) :
    2 * (total - b) ≤ award total a b ∧ award total a b ≤ 2 * a ∧
    2 * (total - a) ≤ award total b a ∧ award total b a ≤ 2 * b := by
  cases h
  unfold award
  omega

/-- Allocating the entire value and giving equal increments above the two
concessions determines the division uniquely. The increments are compared
by cross-addition to avoid truncated subtraction. -/
theorem unique_split {total a b : Nat} (h : Covered total a b) (x y : Nat) :
    (x + y = 2 * total ∧ x + 2 * (total - a) = y + 2 * (total - b)) ↔
    (x = award total a b ∧ y = award total b a) := by
  cases h
  unfold award
  omega

/-- For a garment worth two units, an award of two half-units is half. -/
theorem both_claim_all :
    Covered 2 2 2 ∧ award 2 2 2 = 2 := by
  exact ⟨⟨by decide, by decide, by decide⟩, rfl⟩

/-- Only one unit is disputed, so dividing it requires half-units. -/
theorem whole_against_half :
    Covered 2 2 1 ∧ award 2 2 1 = 3 ∧ award 2 1 2 = 1 := by
  exact ⟨⟨by decide, by decide, by decide⟩, rfl, rfl⟩

/-- Boundary of the generalization: without coverage the formula can
allocate too much, even with both individual claims below the total. -/
example : award 3 1 1 + award 3 1 1 > 2 * 3 := by decide

end Talmud.BavaMetzia.Garment
