import VerifiedTalmud.Catalog

/-!
SOURCE: Meilah 15b:8–10 and 17a:2–6,9.
MODEL: Two separate contexts for aggregation. Use abstract positive units,
with no conversion between ritual measures. For 17a:4 retain Rav Hanin as
reporter without resolving the variant in the name of his teacher.
-/

namespace Talmud.CombinedMeasures
open Catalog

/-- Model the two destinations of the portions at 15b:8–9. -/
def enough (sage : Person) (singleUse : Bool) (meat fat unit : Nat) : Prop :=
  sage = «rabbi-yehoshua-b-hananyah» ∧
  (if singleUse then unit ≤ meat + fat else unit ≤ meat ∨ unit ≤ fat)

theorem splitRequired (a b u : Nat) :
    (enough «rabbi-yehoshua-b-hananyah» true a b u ∧
    ¬ enough «rabbi-yehoshua-b-hananyah» false a b u) ↔
    a < u ∧ b < u ∧ u ≤ a + b := by
  simp [enough]
  omega

theorem exactUnit (a b u : Nat) (h : a + b = u) :
    (enough «rabbi-yehoshua-b-hananyah» true a b u ∧
     ¬ enough «rabbi-yehoshua-b-hananyah» false a b u) ↔ 0 < a ∧ 0 < b := by
  rw [splitRequired]
  omega

theorem halves (n : Nat) (hn : 0 < n) :
    enough «rabbi-yehoshua-b-hananyah» true n n (2*n) ∧
    ¬ enough «rabbi-yehoshua-b-hananyah» false n n (2*n) := by
  rw [exactUnit _ _ _ (by omega)]
  omega

structure Kind where
  impurity : Nat
  threshold : Nat
  deriving DecidableEq

/-- Equality of both descriptors is the Mishnah's class-level test. -/
abbrev compatible (sage : Person) (a b : Kind) : Prop :=
  sage = «rabbi-yehoshua-b-hananyah» ∧
    a.impurity = b.impurity ∧ a.threshold = b.threshold

theorem noBridge (a b c : Kind)
    (h : compatible «rabbi-yehoshua-b-hananyah» a b)
    (k : compatible «rabbi-yehoshua-b-hananyah» b c) :
    compatible «rabbi-yehoshua-b-hananyah» a c := by
  exact ⟨rfl, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

theorem neitherAlone (a : Kind) :
    ∃ b c, b.impurity = a.impurity ∧ c.threshold = a.threshold ∧
      ¬ compatible «rabbi-yehoshua-b-hananyah» a b ∧
      ¬ compatible «rabbi-yehoshua-b-hananyah» a c := by
  refine ⟨⟨a.impurity, a.threshold + 1⟩, ⟨a.impurity + 1, a.threshold⟩, rfl, rfl, ?_⟩
  simp [compatible]

/-- Competing readings of the blood-and-flesh pair within a single class.
    Both sources are whole, or both partial. Mixed provenance is omitted. -/
abbrev pair (reporter : Person) (same whole : Bool) (x y limit : Nat) : Prop :=
  x + y ≥ limit ∧
  ((reporter = «rebbi-hanin» ∧ same = true) ∨
   reporter = «rabbi-yose-b-chanina» ∨
   (reporter = «rav-yosef-b-chiyya» ∧ (whole = true ∨ same = true)))

theorem conflict (same whole : Bool) (x y u : Nat) :
    (pair «rabbi-yose-b-chanina» same whole x y u ∧
    ¬ pair «rebbi-hanin» same whole x y u) ↔
    x + y ≥ u ∧ same = false := by
  cases same <;> simp [pair, «rabbi-yose-b-chanina», «rebbi-hanin», «rav-yosef-b-chiyya»]

theorem reconciliation (same whole : Bool) (x y u : Nat) :
    pair «rav-yosef-b-chiyya» same whole x y u ↔
    (if whole then pair «rabbi-yose-b-chanina» same whole x y u
     else pair «rebbi-hanin» same whole x y u) := by
  cases whole <;> simp [pair, «rabbi-yose-b-chanina», «rebbi-hanin», «rav-yosef-b-chiyya»]

theorem wholeMatters (same : Bool) (x y u : Nat) :
    (pair «rav-yosef-b-chiyya» same true x y u ∧
    ¬ pair «rav-yosef-b-chiyya» same false x y u) ↔
    x + y ≥ u ∧ same = false := by
  rw [reconciliation, reconciliation]
  cases same <;> simp [pair, «rabbi-yose-b-chanina», «rebbi-hanin», «rav-yosef-b-chiyya»]

theorem thresholdShortfall (u : Nat) (h : 2 ≤ u) :
    ∃ x y, 0 < x ∧ x < u ∧ 0 < y ∧ y < u ∧ x + y = u ∧
      pair «rav-yosef-b-chiyya» false true x y u ∧
      ¬ pair «rav-yosef-b-chiyya» false false x y u := by
  refine ⟨1, u - 1, by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [wholeMatters]
  exact ⟨by omega, rfl⟩

end Talmud.CombinedMeasures
