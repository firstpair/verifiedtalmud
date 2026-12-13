import VerifiedTalmud.Catalog

namespace Talmud.WineFlavorTest
open Catalog

/- SOURCE: Avodah Zarah 66b:1–2.
MODELING: Fix the scent of vinegar and taste of wine. Encode imparting taste by a positive threshold at a fixed dilution, not by an asserted numerical ratio. -/

def odor (amount : Nat) := 0<amount

def taste (p : Person) (amount : Nat) (threshold : Nat) := p=rava ∧ threshold≤amount

theorem separatingInterval (amount : Nat) (threshold : Nat) : odor amount ∧ ¬taste rava amount threshold ↔ 0<amount ∧ amount<threshold := by
  unfold odor taste at *
  grind

theorem smallestSample (threshold : Nat) : (∃ q : Nat, odor q ∧ ¬taste rava q threshold) ↔ odor 1 ∧ ¬taste rava 1 threshold := by
  unfold odor taste
  constructor
  · grind
  · intro h
    exact ⟨1,h⟩

end Talmud.WineFlavorTest
