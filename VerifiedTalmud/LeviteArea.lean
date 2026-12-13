import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 56b:1–12 and 57a:1–10.
MODEL: Widths in thousands of cubits and areas in millions of square cubits.
Use the sugya's ratios 3/4 for a disk and 7/5 for a diagonal, as conventions.
The competing explanations use different denominators for "one quarter".
-/

namespace Talmud.LeviteArea
open Catalog

/-- Sides and corners together, omitting the inhabited city. -/
def outer (w : Nat) := 8*w + 16
def inner (w : Nat) := 4*w + 4
def roundBand (w : Nat) := 3*w + 3

def account (sage : Person) (w openSpace denominator : Nat) : Prop :=
  (sage = «bar-adda-the-surveyor» ∧ openSpace = roundBand w ∧ denominator = outer w + w*w) ∨
  (sage = «abaye» ∧ openSpace = roundBand w ∧ denominator = outer w) ∨
  (sage = «ravina-(i)» ∧ openSpace = 4*w ∧ denominator = outer w) ∨
  (sage = «rav-ashi» ∧ openSpace = 4 ∧ denominator = 16)

theorem roundCorrection (w : Nat) :
    4 * roundBand w = 3 * inner w ∧ inner w - roundBand w = w+1 := by
  unfold roundBand inner
  omega

theorem surveyor (w a b : Nat) (h : account «bar-adda-the-surveyor» w a b) :
    4*a = b ↔ w = 2 := by
  simp [account, «bar-adda-the-surveyor», «abaye», «ravina-(i)», «rav-ashi»,
    roundBand, outer] at h
  by_cases small : w < 2
  · have : w = 0 ∨ w = 1 := by omega
    rcases this with rfl | rfl <;> omega
  · obtain ⟨k,rfl⟩ : ∃ k, w = k+2 := ⟨w-2,by omega⟩
    constructor
    · intro eq
      have hh : k*k = 0 := by
        simp [Nat.mul_add, Nat.add_mul] at h
        omega
      have hk := Nat.mul_eq_zero.mp hh
      omega
    · intro eq
      have hk : k = 0 := by omega
      subst k
      omega

theorem excludedCenter (w a b : Nat) (h : account «abaye» w a b) :
    4*a = b ↔ w = 1 := by
  simp [account, «bar-adda-the-surveyor», «abaye», «ravina-(i)», «rav-ashi»,
    roundBand, outer] at h
  omega

theorem twoExamples :
    account «bar-adda-the-surveyor» 2 9 36 ∧ account «abaye» 1 6 24 ∧
    3 * inner 2 > outer 2 ∧ 3 * inner 2 = outer 2 + 2*2 := by
  unfold account roundBand inner outer
  decide

theorem sidesOnly (w a b : Nat) (h : account «ravina-(i)» w a b) :
    4*a = b ↔ w = 2 := by
  simp [account, «bar-adda-the-surveyor», «abaye», «ravina-(i)», «rav-ashi»,
    roundBand, outer] at h
  omega

theorem corners (w a b : Nat) (h : account «rav-ashi» w a b) :
    4*a = b ∧ (4*a = outer w ↔ w = 0) := by
  simp [account, «bar-adda-the-surveyor», «abaye», «ravina-(i)», «rav-ashi»] at h
  unfold outer
  omega

/-- The occupied disk and its surveyed square have different areas.
    Use quarter-square units to avoid rounding. -/
def protrusion (objector : Person) (width gap : Nat) : Prop :=
  objector = «rav-havivi-of-mehoza» ∧ 3*(width*width) + gap = 4*(width*width)

theorem unbuilt (w g : Nat) (h : protrusion «rav-havivi-of-mehoza» w g) :
    g = w*w ∧ (g = 0 ↔ w = 0) := by
  unfold protrusion at h
  have e : g = w*w := by omega
  simp [e, Nat.mul_eq_zero]

/-- Test the attempted linear use of the area ratio against the reply. -/
def proposedGain (speaker : Person) (side gain : Nat) : Prop :=
  (speaker = «rav-hanilai-of-mehoza» ∧ 3*gain = side) ∨
  (speaker = «rav-ashi» ∧ 5*gain = 2*side)

theorem mismatch (side x y : Nat) (h : side > 0)
    (p : proposedGain «rav-hanilai-of-mehoza» side x)
    (q : proposedGain «rav-ashi» side y) :
    y > x ∧ 15*(y-x) = side := by
  simp [proposedGain, «rav-hanilai-of-mehoza», «rav-ashi»] at p q
  omega

theorem diagonal :
    proposedGain «rav-hanilai-of-mehoza» 6000 2000 ∧
    proposedGain «rav-ashi» 6000 2400 ∧ 2400/2 + 2400 = 3600 := by
  unfold proposedGain
  decide

end Talmud.LeviteArea
