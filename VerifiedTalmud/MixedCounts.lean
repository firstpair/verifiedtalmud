import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 80a:1–4,9–15 and 80b:1–4.
MODEL: Two different arguments about mixtures. The first compares the
number of placements. The second asks what a mixed share can guarantee.
General bounds below are mathematical tests of the readings, not rulings
for mixtures beyond those in the text.
-/

namespace Talmud.MixedCounts
open Catalog

/-- Compare the two counts on offer. Each sage retains one objection
    and limits the opposite objection to an unmixed case. -/
def possible (sage : Person) (low high n : Nat) : Prop :=
  (n = low ∨ n = high) ∧
  ((sage = «rabbi-eliezer-b-hyrcanus» ∧ n ≥ high) ∨
   (sage = «rabbi-yehoshua-b-hananyah» ∧ n ≤ low))

theorem sharedAnswer (a b : Nat) (h : a ≤ b) :
    (∃ n, possible «rabbi-eliezer-b-hyrcanus» a b n ∧
      possible «rabbi-yehoshua-b-hananyah» a b n) ↔ a = b := by
  constructor
  · rintro ⟨n,e,j⟩
    simp [possible, «rabbi-eliezer-b-hyrcanus», «rabbi-yehoshua-b-hananyah»] at e j
    omega
  · rintro rfl
    exact ⟨a, ⟨Or.inl rfl, Or.inl ⟨rfl, Nat.le_refl _⟩⟩,
      ⟨Or.inl rfl, Or.inr ⟨rfl, Nat.le_refl _⟩⟩⟩

theorem endpoints (e j : Nat) (he : possible «rabbi-eliezer-b-hyrcanus» 1 4 e)
    (hj : possible «rabbi-yehoshua-b-hananyah» 1 4 j) :
    e - j = 3 ∧ e - 1 = 4 - j ∧ 4 - e = 0 ∧ j - 1 = 0 := by
  simp [possible, «rabbi-eliezer-b-hyrcanus», «rabbi-yehoshua-b-hananyah»] at he hj
  omega

theorem tradeoff (a b n : Nat) (ha : a ≤ n) (hb : n ≤ b) :
    n - a + (b - n) = b - a ∧ (a < n ∧ n < b → n - a > 0 ∧ b - n > 0) := by
  omega

/-- The additional argument gives avoiding an active excess priority. -/
theorem leastAction (a b n : Nat) (hab : a < b)
    (hn : possible «rabbi-yehoshua-b-hananyah» a b n) :
    n < b ∧ ∀ k, a ≤ k → k ≤ b → (k - a = 0 ↔ k = n) := by
  simp [possible, «rabbi-eliezer-b-hyrcanus», «rabbi-yehoshua-b-hananyah»] at hn
  constructor
  · omega
  · intro k hk hkb
    omega

/-- Compare two explanations of a pair of equal applications.
    Each contains 'part' of the qualifying component in common units.
    Test sufficiency before Rava's extra penalty. -/
def sufficient (reader : Person) (part target : Nat) : Prop :=
  (reader = «rabbi-shimon-b-lakish» ∧ part ≥ target) ∨
  (reader = «rava» ∧ part > 0)

theorem exactGap (part target : Nat) :
    (sufficient «rava» part target ∧ ¬ sufficient «rabbi-shimon-b-lakish» part target) ↔
    0 < part ∧ part < target := by
  simp [sufficient, «rava», «rabbi-shimon-b-lakish»]

theorem balanced (half : Nat) (h : 0 < half) :
    sufficient «rava» half (2*half) ∧
    ¬ sufficient «rabbi-shimon-b-lakish» half (2*half) ∧
    sufficient «rabbi-shimon-b-lakish» (half+half) (2*half) := by
  simp [sufficient, «rava», «rabbi-shimon-b-lakish»]
  omega

theorem twoNeeded (part target : Nat) :
    (¬ sufficient «rabbi-shimon-b-lakish» part target ∧
     sufficient «rabbi-shimon-b-lakish» (part+part) target) ↔
     part < target ∧ target ≤ 2*part := by
  simp [sufficient, «rava», «rabbi-shimon-b-lakish»]
  omega

/-- Without uniform mixing constrain a draw only by the available stocks.
    'wanted' denotes the qualifying amount in a draw of size n. -/
def draw (reader : Person) (a b n wanted : Nat) : Prop :=
  reader = «rav-ashi» ∧ wanted ≤ a ∧ wanted ≤ n ∧ n-wanted ≤ b

theorem guaranteed (a b n : Nat) (h : n ≤ a+b) :
    ((∃ w, draw «rav-ashi» a b n w) ∧
     (∀ w, draw «rav-ashi» a b n w → 0 < w)) ↔ b < n := by
  constructor
  · rintro ⟨_,all⟩
    apply Classical.byContradiction
    intro hn
    have := all 0 ⟨rfl, by omega, by omega, by omega⟩
    omega
  · intro hb
    refine ⟨⟨n-b, rfl, by omega, by omega, by omega⟩, ?_⟩
    intro w hw
    unfold draw at hw
    omega

theorem sharpLowerBound (a b n : Nat) (h : n ≤ a+b) :
    draw «rav-ashi» a b n (n-b) ∧ ∀ w, draw «rav-ashi» a b n w → n-b ≤ w := by
  refine ⟨⟨rfl,by omega,by omega,by omega⟩,?_⟩
  intro w hw
  unfold draw at hw
  omega

theorem noGuaranteeBelow (a b : Nat) (h : b < a) :
    ∃ w, draw «rav-ashi» a b (b+1) w ∧ 0 < w ∧ (b+1)-w = b := by
  exact ⟨1, ⟨rfl, by omega, by omega, by omega⟩, by omega, by omega⟩

end Talmud.MixedCounts
