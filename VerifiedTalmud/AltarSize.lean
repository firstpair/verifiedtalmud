import VerifiedTalmud.Catalog

namespace Talmud.AltarSize
open Catalog

/- SOURCE: Zevachim 59b:4–8, 60a:1–3. The verbal analogy applies
to width for Yehuda and height for Yose. Use u positive ticks per
cubit. A curtain measurement is kept separate from the altar height. -/
def fromCenter (speaker prophet : Person) (reading side : Nat) : Prop :=
  speaker = Person.yehuda ∧ prophet = ezekiel ∧ side = reading + reading

def dimensions (speaker builder : Person) (u side height : Nat) : Prop :=
  builder = moses ∧ 0 < u ∧
    ((speaker = «rabbi-yose-b-chalafta» ∧ side = 5*u ∧ height = 2*side) ∨
     (speaker = Person.yehuda ∧ fromCenter speaker ezekiel (5*u) side ∧ height = 3*u))

private theorem ne : Person.yehuda ≠ «rabbi-yose-b-chalafta» := by decide

theorem center_readings (u x y : Nat) (hu : 0 < u)
    (a : fromCenter Person.yehuda ezekiel (12*u) x)
    (b : fromCenter Person.yehuda ezekiel (5*u) y) :
    x = 24*u ∧ y = 10*u ∧ x ≠ 12*u ∧ y ≠ 5*u := by
  unfold fromCenter at a b
  omega

theorem two_shapes (u side height : Nat) (hu : 0 < u) :
    (dimensions «rabbi-yose-b-chalafta» moses u side height ↔
      side = 5*u ∧ height = 10*u) ∧
    (dimensions Person.yehuda moses u side height ↔
      side = 10*u ∧ height = 3*u) := by
  simp [dimensions, ne, Ne.symm ne, fromCenter, hu]
  omega

theorem competing_proportions (u s h t k : Nat)
    (a : dimensions «rabbi-yose-b-chalafta» moses u s h)
    (b : dimensions Person.yehuda moses u t k) :
    t = 2*s ∧ h = t ∧ h = k + 7*u ∧ s < t ∧ h > k := by
  have hu := a.2.1
  have := (two_shapes _ _ _ hu).1.mp a
  have := (two_shapes _ _ _ hu).2.mp b
  omega

theorem no_joint_literal (p : Person) (u : Nat) (hu : 0 < u) :
    ¬ dimensions p moses u (5*u) (3*u) := by
  unfold dimensions fromCenter
  omega

/- SOURCE: 59b:9–10 and 60a:1–2. The three cubits begin at
the ledge and the five at the rim under Yose's reading. -/
def referenceLevels (p : Person) (u ledge rim curtain : Nat) : Prop :=
  p = «rabbi-yose-b-chalafta» ∧ ledge + 3*u = rim ∧ rim + 5*u = curtain

theorem offsets (u s h ledge curtain : Nat)
    (h₁ : dimensions «rabbi-yose-b-chalafta» moses u s h)
    (h₂ : referenceLevels «rabbi-yose-b-chalafta» u ledge h curtain) :
    ledge = 7*u ∧ curtain = 15*u ∧ curtain - ledge = 8*u := by
  have := (two_shapes _ _ _ h₁.2.1).1.mp h₁
  unfold referenceLevels at h₂
  omega

/- SOURCE: Zevachim 62a:11,13–14. Abaye understands Rav Yosef's one
cubit as the inner working width after two one-cubit strips per edge.
The five-cubit example is explicit. Applying the same margins to a
hypothetical ten-cubit side is a separate modeling assumption. -/
def innerWidth (explainer teacher : Person) (u side inner : Nat) : Prop :=
  explainer = abaye ∧ teacher = «rav-yosef-b-chiyya» ∧ side = inner + 4*u

theorem inner_one (u s h w : Nat)
    (a : dimensions «rabbi-yose-b-chalafta» moses u s h)
    (b : innerWidth abaye «rav-yosef-b-chiyya» u s w) :
    w = u ∧ w < s := by
  have hu := a.2.1
  have := (two_shapes _ _ _ hu).1.mp a
  unfold innerWidth at b
  omega

theorem same_margins (u s h t k w x : Nat)
    (a : dimensions «rabbi-yose-b-chalafta» moses u s h)
    (b : dimensions Person.yehuda moses u t k)
    (c : innerWidth abaye «rav-yosef-b-chiyya» u s w)
    (d : innerWidth abaye «rav-yosef-b-chiyya» u t x) :
    x = 6*w ∧ t = 2*s := by
  have hu := a.2.1
  have := (two_shapes _ _ _ hu).1.mp a
  have := (two_shapes _ _ _ hu).2.mp b
  unfold innerWidth at c d
  omega

/- SOURCE: 59b:1–5. Compare counts per usable square cubit by
cross multiplication. Solomon's first count is 1,000. Keep the
second count and usable area as parameters. No equivalence of kinds,
durations or actual capacity is asserted. -/
def denser (king builder : Person) (side laterCount laterArea : Nat) : Prop :=
  king = «king-solomon» ∧ builder = moses ∧
    laterCount * (side*side) < 1000 * laterArea

theorem sensitivity (n area : Nat) :
    (denser «king-solomon» moses 1 n area ∧ ¬ denser «king-solomon» moses 6 n area) ↔
    n < 1000*area ∧ 1000*area ≤ 36*n := by
  simp [denser]
  omega

theorem reversal_example :
    denser «king-solomon» moses 1 142000 400 ∧
    ¬ denser «king-solomon» moses 6 142000 400 ∧
    1000*400 < 142000*(6*6) := by
  unfold denser
  decide

end Talmud.AltarSize
