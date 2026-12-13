import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:1:12-13. Rabbi Yohanan treats the two planting orientations alike while Rabbi Zeira questions growth from a prohibited lower part.
MODEL: Model the possible obligation of an upper fence segment through the lower food segment only as an objection. Compare with independent upper use. Assume the stated physical boundary can be identified.
-/
namespace Talmud.FenceSegmentChallenge
open Catalog

def test (v : Person) (l u : Prop) := (v=«rabbi-yochanan-b-napacha» ∧ u) ∨ (v=«rav-zera» ∧ (l ∨ u))

theorem criterion (l u : Prop) :
    test «rav-zera» l u ∧ ¬test «rabbi-yochanan-b-napacha» l u ↔ l ∧ ¬u := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-zera»] at * <;> grind

theorem boundary (l u : Prop) :
    (test «rabbi-yochanan-b-napacha» l u ↔ test «rabbi-yochanan-b-napacha» u l) ↔ (test «rav-zera» l u → l ∧ u) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-zera»] at * <;> grind

end Talmud.FenceSegmentChallenge
