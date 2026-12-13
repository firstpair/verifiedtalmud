import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 2:4:1–4.
MODEL: Compare alternative ways to assign responsibility. Hold the
identity of the higher-margin party fixed when changing containers.
Treat the baker puzzle separately from the gain calculation.
-/

namespace Talmud.BakersMeasures
open Catalog

def baker (teacher : Person) (pure retail : Bool) : Prop :=
  (teacher = «rabbi-yochanan-b-napacha» ∧ pure = true) ∨
  (teacher = «rabbi-elazar-b-pedat» ∧ retail = true)

theorem varyOne (p r : Bool) :
    (baker «rabbi-yochanan-b-napacha» p r ↔ baker «rabbi-elazar-b-pedat» p r) ↔ p = r := by
  cases p <;> cases r <;> unfold baker <;> decide

def seller (reporter source : Person) (sellerGain buyerGain : Nat) : Prop :=
  reporter = «rabbi-ila-jerusalem» ∧ source = «rabbi-yochanan-b-napacha» ∧
    buyerGain < sellerGain

theorem jointCost (s b cost : Nat) (h : cost ≤ s) :
    seller «rabbi-ila-jerusalem» «rabbi-yochanan-b-napacha» (s-cost) (b-cost) ↔
    seller «rabbi-ila-jerusalem» «rabbi-yochanan-b-napacha» s b ∧ cost < s := by
  simp [seller]
  omega

theorem shiftedMargin (s b k : Nat) (hk : k ≤ s) :
    seller «rabbi-ila-jerusalem» «rabbi-yochanan-b-napacha» (s-k) (b+k) ↔
    2*k < s-b := by
  simp [seller]
  omega

def outlet (teacher : Person) (retail : Bool) :=
  teacher = «rabbi-nehemiyah» ∧ retail = true

theorem clash (s b : Nat) (r : Bool) (h : s ≠ b) :
    (¬ (seller «rabbi-ila-jerusalem» «rabbi-yochanan-b-napacha» s b ↔
      outlet «rabbi-nehemiyah» r)) ↔
    (r = true ∧ s < b) ∨ (r = false ∧ b < s) := by
  cases r <;> simp [seller,outlet] <;> omega

theorem commonProfit (s b k : Nat) :
    seller «rabbi-ila-jerusalem» «rabbi-yochanan-b-napacha» (s+k) (b+k) ↔
    seller «rabbi-ila-jerusalem» «rabbi-yochanan-b-napacha» s b := by
  simp [seller]

end Talmud.BakersMeasures
