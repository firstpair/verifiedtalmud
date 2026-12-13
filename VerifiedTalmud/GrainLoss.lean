import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 40a:5–16. The standard deduction applies to
mixed produce when withdrawals were not tracked. The rule is an
accounting convention, not an estimate of actual biological loss.
DISPUTE: Rabbi Yohanan ben Nuri limits the quantity base to one kor.
Rabbi Yehuda exempts large deposits, with ten kor specified at 40a:13.
MODELING: Use positive whole kor, the standard rate below ten for
Rabbi Yehuda, and a fixed accounting period for comparisons.
Annual rates are in half-kav per kor. Rav Nahman's seasonal proposal
is compared separately rather than composed with the other rules.
-/

namespace Talmud.GrainLoss
open Catalog

def basis (sage : Person) (kor units : Nat) :=
  (sage = «rabbi-yohanan-b-nuri» ∧ units = 1) ∨
  (sage = «rabbi-yehudah-b-ilai» ∧ units = if kor < 10 then kor else 0)

theorem agreement (k x y : Nat) (hk : 0 < k)
    (a : basis «rabbi-yohanan-b-nuri» k x) (b : basis «rabbi-yehudah-b-ilai» k y) :
    (x = y ↔ k = 1) ∧ (x < y ↔ 2 ≤ k ∧ k < 10) ∧ (y < x ↔ 10 ≤ k) := by
  simp [basis, «rabbi-yohanan-b-nuri», «rabbi-yehudah-b-ilai»] at a b
  split at b <;> omega

theorem rate_invariance (k x y rate : Nat) (hk : 0 < k) (hr : 0 < rate)
    (a : basis «rabbi-yohanan-b-nuri» k x) (b : basis «rabbi-yehudah-b-ilai» k y) :
    rate*x = rate*y ↔ k = 1 := by
  rw [← (agreement k x y hk a b).1]
  exact ⟨Nat.eq_of_mul_eq_mul_left hr, congrArg (rate * ·)⟩

theorem combining_deposits (k l x y z : Nat)
    (a : basis «rabbi-yehudah-b-ilai» k x) (b : basis «rabbi-yehudah-b-ilai» l y)
    (c : basis «rabbi-yehudah-b-ilai» (k+l) z) :
    z ≤ x+y ∧ (z < x+y ↔ 10 ≤ k+l ∧ (0 < k ∧ k < 10 ∨ 0 < l ∧ l < 10)) := by
  simp [basis, «rabbi-yohanan-b-nuri», «rabbi-yehudah-b-ilai»] at a b c
  split at a <;> split at b <;> split at c <;> omega

theorem mice_alone (k l x y z : Nat)
    (a : basis «rabbi-yohanan-b-nuri» k x) (b : basis «rabbi-yohanan-b-nuri» l y)
    (c : basis «rabbi-yohanan-b-nuri» (k+l) z) (hk : 0 < k) (hl : 0 < l) :
    x+y = z+1 ∧ (k+l)-z = (k-x) + (l-y) + 1 := by
  simp [basis, «rabbi-yohanan-b-nuri», «rabbi-yehudah-b-ilai»] at a b c
  omega

def large (reporter teacher : Person) (k : Nat) :=
  reporter = «rabbah-bar-bar-chanah» ∧ teacher = «rabbi-yochanan-b-napacha» ∧ k ≥ 10

def offset (sage : Person) (rainyReturn : Prop) :=
  sage = «rav-nachman-b-yaakov» ∧ rainyReturn

theorem compare_exemptions (k : Nat) (rain : Prop) :
    (¬ (large «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» k ↔
        offset «rav-nachman-b-yaakov» rain)) ↔
    (k < 10 ∧ rain) ∨ (10 ≤ k ∧ ¬ rain) := by
  simp [large, offset]
  grind

def rice (reporter teacher : Person) (shelled : Bool) (units n : Nat) :=
  reporter = «rabbah-bar-bar-chanah» ∧ teacher = «rabbi-yochanan-b-napacha» ∧
  n = if shelled then 9*units else 36*units

theorem rice_comparison (units x y : Nat)
    (a : rice «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» true units x)
    (b : rice «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» false units y) :
    y = 4*x ∧ (x = y ↔ units = 0) := by
  simp [rice] at a b
  omega

theorem size_can_mask_rate (k l n : Nat)
    (a : rice «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» true k n) :
    rice «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» false l n ↔ k = 4*l := by
  simp [rice] at a ⊢
  omega

/-- Isolate the identification problem before assigning any loss rate. -/
def balance (initial remaining withdrawn lost : Nat) :=
  initial = remaining + withdrawn + lost

theorem known_withdrawal (i r w x y : Nat)
    (h : balance i r w x) (h' : balance i r w y) : x = y := by
  unfold balance at *
  omega

theorem ambiguous_shortage (i r : Nat) :
    (∃ w w' x y, balance i r w x ∧ balance i r w' y ∧ x ≠ y) ↔ r < i := by
  unfold balance
  constructor
  · rintro ⟨w,w',x,y,h⟩
    omega
  · intro h
    exact ⟨i-r,0,0,i-r,by omega⟩

end Talmud.GrainLoss
