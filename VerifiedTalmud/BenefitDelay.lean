import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 102a:2-6. Yose admits laundering but excludes the poultice. The Sages instead compare benefit with consumption.
MODEL: Use the two stated filters only, and assume benefit is not earlier than consumption.
-/
namespace Talmud.BenefitDelay
open Catalog

def passes (v : Option Person) (common : Prop) (cost benefit : Nat) :=
  if v=some «rabbi-yose-b-chalafta» then common else cost=benefit

theorem distinguish (c : Prop) (x y : Nat) (h : x≤y) :
    passes (some «rabbi-yose-b-chalafta») c x y ∧ ¬passes none c x y ↔ c ∧ x<y := by
  simp [passes]; omega

theorem timingAlone (x y : Nat) :
    ¬∃ rule : Nat → Nat → Prop, ∀ c, passes (some «rabbi-yose-b-chalafta») c x y ↔ rule x y := by
  rintro ⟨r,h⟩; have p := h True; have q := h False; simp [passes] at *; exact q p

end Talmud.BenefitDelay
