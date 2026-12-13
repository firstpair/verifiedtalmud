import VerifiedTalmud.Catalog

/-! Taanit 6a:9–13. SOURCE: three lists of dates, and the Gemara links
seven successive days to Rabbi Yose. MODEL: Kislev is a parameter K
counted on the same scale as Marḥeshvan. Distinguish seven numbered
dates, seven elapsed days, and merely reaching the next milestone.
These tests concern the calendar only, not the definition of rainfall. -/
namespace Talmud.RainIntervals
open Catalog

structure Dates where
  first : Nat
  middle : Nat
  last : Nat
def teaches (p : Person) (k : Nat) (x : Dates) :=
  (p = «rabbi-meir» ∧ x = ⟨3,7,17⟩) ∨
  (p = «rabbi-yehudah-b-ilai» ∧ x = ⟨7,17,23⟩) ∨
  (p = «rabbi-yose-b-chalafta» ∧ x = ⟨17,23,k⟩)

def reaches (span : Nat) (a b : Nat) := ∃ start : Nat, start ≤ a ∧ b ≤ start + span
def both (x : Dates) (span : Nat) := reaches span x.first x.middle ∧ reaches span x.middle x.last
def uniform (x : Dates) := x.middle - x.first = x.last - x.middle

theorem span_test (a b d : Nat) : reaches d a b ↔ b ≤ a+d := by
  constructor
  · rintro ⟨s,h,u⟩; omega
  · exact fun h => ⟨a,Nat.le_refl _,h⟩

theorem minimum (x : Dates) (d : Nat) :
    both x d ↔ max (x.middle-x.first) (x.last-x.middle) ≤ d := by
  simp only [both,span_test]; omega

theorem common_date (p : Person) (k : Nat) (x : Dates) (h : teaches p k x) :
    (p = «rabbi-meir» ∧ x.last = 17) ∨
    (p = «rabbi-yehudah-b-ilai» ∧ x.middle = 17) ∨
    (p = «rabbi-yose-b-chalafta» ∧ x.first = 17) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem first_two (d k : Nat) :
    (∀ p x, teaches p k x → p = «rabbi-meir» ∨ p = «rabbi-yehudah-b-ilai» → both x d) ↔
    10 ≤ d := by
  constructor
  · intro h
    have t := h _ _ (.inl ⟨rfl,rfl⟩) (.inl rfl)
    simpa [minimum] using t
  · intro hd p x hx hp
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [minimum] using hd
    · simpa [minimum] using hd
    · exact False.elim ((by decide : ¬ («rabbi-yose-b-chalafta» = «rabbi-meir» ∨
        «rabbi-yose-b-chalafta» = «rabbi-yehudah-b-ilai»)) hp)

theorem isolate (p : Person) (x : Dates) (d k : Nat) (h : teaches p k x) (hd : d < 10) :
    both x d ↔ p = «rabbi-yose-b-chalafta» ∧ 6 ≤ d ∧ k ≤ 23+d := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [both,span_test,show «rabbi-meir» ≠ «rabbi-yose-b-chalafta» by decide,
      show «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» by decide] <;> omega

theorem seven_dates (p : Person) (x : Dates) (k : Nat) (h : teaches p k x) (hk : 30 ≤ k) :
    ¬ both x 6 := by rw [isolate p x 6 k h (by decide)]; omega

theorem seven_elapsed (p : Person) (x : Dates) (k : Nat) (h : teaches p k x) (hk : 30 ≤ k) :
    both x 7 ↔ p = «rabbi-yose-b-chalafta» ∧ k = 30 := by
  rw [isolate p x 7 k h (by decide)]
  simp [show k ≤ 23+7 ↔ k = 30 by omega]

theorem least_robust (d : Nat) :
    (∀ k x, 30 ≤ k → k ≤ 31 → teaches «rabbi-yose-b-chalafta» k x → both x d) ↔
      8 ≤ d := by
  constructor
  · intro h
    have t := h 31 _ (by decide) (by decide) (.inr (.inr ⟨rfl,rfl⟩))
    simpa [minimum] using t
  · intro hd k x hk hl hx
    simp [teaches,show «rabbi-yose-b-chalafta» ≠ «rabbi-meir» by decide,
      show «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» by decide] at hx
    subst x
    rw [minimum]
    simp; omega

theorem unequal (x : Dates) (k : Nat) (hk : 30 ≤ k)
    (h : teaches «rabbi-yose-b-chalafta» k x) : ¬ uniform x := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [uniform] <;> omega

theorem all_three (x : Dates) (k : Nat) (hk : 30 ≤ k) (p : Person)
    (h : teaches p k x) : ¬ reaches 7 x.first x.last := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [span_test] <;> omega
end Talmud.RainIntervals
