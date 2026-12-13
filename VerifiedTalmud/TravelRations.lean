import VerifiedTalmud.WanderingWeek
/-! Shabbat 69b:6–7. MODEL: initially no stored food, constant daily
need, no loss in storage. Every day may be Shabbat when no date
is known, so work on any day may supply at most the day's need.
This tests the interlocutors' proposed double ration by conservation. -/
namespace Talmud.TravelRations
open Catalog

def supplied (work : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => supplied work n + work n
def viable (speaker : Person) (need : Nat) (work : Nat → Nat) :=
  speaker = «rava» ∧ (∀ d, work d ≤ need) ∧ (∀ n, n*need ≤ supplied work n)

theorem upper (work : Nat → Nat) (need n : Nat) (h : ∀ d, work d ≤ need) :
    supplied work n ≤ n*need := by
  induction n with
  | zero => simp [supplied]
  | succ n ih =>
    rw [supplied,Nat.succ_mul]; exact Nat.add_le_add ih (h n)

theorem balanced (need : Nat) (work : Nat → Nat) (h : viable «rava» need work) (n : Nat) :
    supplied work n = n*need :=
  Nat.le_antisymm (upper _ _ _ h.2.1) (h.2.2 n)

theorem unique (need : Nat) (work : Nat → Nat) :
    viable «rava» need work ↔ ∀ d, work d = need := by
  constructor
  · intro h d
    have t := balanced need work h (d+1)
    rw [supplied,balanced need work h d,Nat.succ_mul] at t
    exact Nat.add_left_cancel t
  · intro h
    refine ⟨rfl,fun d => Nat.le_of_eq (h d),fun n => ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [supplied,h,Nat.succ_mul]; exact Nat.add_le_add_right ih _

theorem skipped (n d : Nat) (work : Nat → Nat) (h : ∀ i, work i ≤ n)
    (l : work d < n) : supplied work (d+1) < (d+1)*n := by
  rw [supplied,Nat.succ_mul]
  have := upper work n d h
  omega

theorem marked (n : Nat) (hn : 0 < n) (work : Nat → Nat) (h : viable «rava» n work)
    (d : Nat) (hd : WanderingWeek.marks «rav-huna» d) :
    0 < work d ∧ work (d-1) < 2*n ∧ work (d-1) = work d ∧ d ≠ 0 := by
  have t := (unique n work).mp h
  have := (WanderingWeek.protocols d).1.mp hd
  rw [t,t]; omega

theorem preceding_risk (elapsed t : Nat) (h : WanderingWeek.marks «rav-huna» t) :
    WanderingWeek.certainWeekday «rava» true (elapsed+(t-1)) ↔ elapsed%7 = 2 := by
  have := (WanderingWeek.protocols t).1.mp h
  simp [WanderingWeek.departure]; omega

theorem unknown_offset (t : Nat) (h : WanderingWeek.marks «rav-huna» t) :
    (∃ e, WanderingWeek.certainWeekday «rava» true (e+(t-1))) ∧
    (∃ e, ¬ WanderingWeek.certainWeekday «rava» true (e+(t-1))) := by
  exact ⟨⟨2,(preceding_risk 2 t h).mpr rfl⟩,0,fun k => (by decide : ¬ 0%7 = 2)
    ((preceding_risk 0 t h).mp k)⟩

-- The answer relies on absence of a reserve. A single day's initial
-- supply would change this resource constraint alone.
theorem reserve (need saved before : Nat) (h : before ≤ need) :
    (saved + before ≥ need ∧ saved + before ≥ need+need) ↔
    saved ≥ need + (need-before) := by omega
end Talmud.TravelRations
