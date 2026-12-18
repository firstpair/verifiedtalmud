import VerifiedTalmud.Catalog

namespace Talmud.WeeklyMeals
open Catalog
set_option autoImplicit false

/-! Ketubot 64b:8–16. MODELING: a two-kav weekly allowance,
twelve weekday meals, the disputed Sabbath count, and the specified
guest allowance. The Friday-evening proposal is examined separately. -/

inductive Scale where | raw | third | half | small
  deriving DecidableEq

def basis : Scale → Person
  | .small => «shimon-bar-yochai»
  | _ => «rabbi-yohanan-b-berokah»

def meals : Scale → Nat
  | .raw => 8
  | .third => 12
  | .half => 16
  | .small => 18

/-- For an unadjusted count b, retaining k out of n parts of the
nominal wheat in each loaf, the adjusted count m solves k m = n b. -/
def deduction (p : Person) (s : Scale) : Prop :=
  p = «rav-chisda» ∧ (s = .third ∨ s = .half)

theorem grocer_adjustments (b m n : Nat) (third : 2*m = 3*b) (half : n = 2*b) :
    (deduction «rav-chisda» .third ∧ deduction «rav-chisda» .half ∧ basis .third = «rabbi-yohanan-b-berokah» ∧ basis .half = «rabbi-yohanan-b-berokah») ∧
    (b ≤ m ∧ m ≤ n ∧ m-b = n-m) := by
  refine ⟨by simp [deduction,basis], ?_⟩
  omega

theorem friday_not_enough (needed outside : Nat)
    (minimum : 14 ≤ needed) (one : outside ≤ 1) :
    (deduction «rav-chisda» .third ∧ basis .third = «rabbi-yohanan-b-berokah») ∧
    (meals .third + outside < needed) := by
  refine ⟨by simp [deduction,basis], ?_⟩
  simp [meals]
  omega

inductive Sabbath where | three | four
def speaker : Sabbath → Option Person
  | .three => none
  | .four => some «rabbi-hidqa»

def required : Sabbath → Nat
  | .three => 3
  | .four => 4

def fits (s : Scale) (v : Sabbath) (guests : Nat) :=
  meals s = 12 + required v + guests

theorem guest_difference (s : Scale) (v : Sabbath)
    (h : speaker v = some «rabbi-hidqa») (g : Nat) :
    fits s v g ↔ fits s .three (g + 1) := by
  cases v <;> simp [speaker,fits,required] at *
  omega

theorem viable (s : Scale) (v : Sabbath) :
    (speaker .four = some «rabbi-hidqa» ∧ basis .half = «rabbi-yohanan-b-berokah» ∧ basis .small = «shimon-bar-yochai») ∧
    ((∃ g, fits s v g) ↔ s = .half ∨ s = .small) := by
  refine ⟨by decide, ?_⟩
  rw [show (∃ g, fits s v g) ↔ 12 + required v ≤ meals s by
    unfold fits
    exact ⟨fun ⟨g,h⟩ => by omega, fun h => ⟨meals s - (12 + required v),by omega⟩⟩]
  cases s <;> cases v <;> decide

theorem zero_guests (s : Scale) (v : Sabbath) :
    fits s v 0 ↔ basis s = «rabbi-yohanan-b-berokah» ∧
      s = .half ∧ speaker v = some «rabbi-hidqa» := by
  cases s <;> cases v <;> simp [fits,meals,required,basis,speaker]

theorem identifies_scale (s : Scale) (v : Sabbath) (g : Nat) (h : fits s v g) :
    (basis s = «shimon-bar-yochai» ↔ 2 ≤ g) ∧
    (basis s = «rabbi-yohanan-b-berokah» ↔ g ≤ 1) := by
  cases s <;> cases v <;>
    simp [fits,required,meals,basis,«shimon-bar-yochai»,«rabbi-yohanan-b-berokah»] at * <;> omega

theorem reconstruct (s t : Scale) (v w : Sabbath) (g : Nat)
    (a : fits s v g) (b : fits t w g) :
    (speaker .four = some «rabbi-hidqa» ∧ basis .half = «rabbi-yohanan-b-berokah» ∧ basis .small = «shimon-bar-yochai») ∧
    (s = t ∧ v = w) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> cases v <;> cases w <;>
    simp [fits,meals,required] at * <;> omega

end Talmud.WeeklyMeals
