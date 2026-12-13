import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 146a:8. Aha Sar HaBira's case at Usha in 146a:7 and Rav Ashi's possible addition.
MODEL: Test the price inference only, in equal subunits of one dinar.
-/
namespace Talmud.DrinkValuation
open Catalog

def meets (v : Person) (base extra unit : Nat) :=
  unit ≤ base + (if v = «rav-ashi» then extra else 0)

theorem leastExtra (base extra unit : Nat) :
    meets «rav-ashi» base extra unit ↔ unit - base ≤ extra := by
  simp [meets]
  omega

theorem undecided (base unit : Nat) (h : base < unit) :
    ¬ meets «rav-ashi» base 0 unit ∧ meets «rav-ashi» base (1000*unit) unit := by
  simp [meets]
  omega

def collected (report : Person) (consumable : Prop) :=
  report = «rabbi-acha-sar-habirah» ∧ ¬ consumable

theorem sameEvidence (base unit : Nat) (h : base < unit) :
    ∃ extra₁ extra₂ : Nat,
      ¬ meets «rav-ashi» base extra₁ unit ∧ meets «rav-ashi» base extra₂ unit ∧
      ¬ collected «rabbi-acha-sar-habirah» True ∧ collected «rabbi-acha-sar-habirah» False := by
  obtain ⟨lo,hi⟩ := undecided base unit h
  exact ⟨0,1000*unit,lo,hi,by simp [collected],by simp [collected]⟩

end Talmud.DrinkValuation
