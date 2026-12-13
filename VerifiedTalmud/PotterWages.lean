import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 6:6:2. Nehemiah returns the coat and subsequently pays the worker.
MODEL: two transfers assessed in common whole units. Compare the worker's
position with full restoration. No damages award or general rule follows.
-/
namespace Talmud.PotterWages
open Catalog

def settlement (owner : Person) (coat wage returned paid deficit : Nat) :=
  owner = «rebbi-nehemiah-the-potter» ∧ returned ≤ coat ∧ paid ≤ wage ∧
  deficit + returned + paid = coat + wage

theorem completion (c w r p : Nat) :
    settlement «rebbi-nehemiah-the-potter» c w r p 0 ↔ r = c ∧ p = w := by
  simp [settlement]
  omega

theorem distinction (c w x y : Nat)
    (first : settlement «rebbi-nehemiah-the-potter» c w c 0 x)
    (second : settlement «rebbi-nehemiah-the-potter» c w c w y) :
    x - y = w ∧ (x = y ↔ w = 0) := by
  unfold settlement at *
  omega

theorem missingTransfer (c w : Nat) (positive : 0 < w) :
    ¬∃ f : Nat → Nat, ∀ r p d, settlement «rebbi-nehemiah-the-potter» c w r p d →
      f r = d := by
  rintro ⟨f,h⟩
  have a := h c 0 w (by simp [settlement]; omega)
  have b := h c w 0 (by simp [settlement])
  omega

end Talmud.PotterWages
