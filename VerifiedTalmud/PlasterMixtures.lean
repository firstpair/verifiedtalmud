import VerifiedTalmud.Catalog

namespace Talmud.PlasterMixtures
open Catalog

/- SOURCE: Bava Batra 60b:10.
MODELING: Compare counts of independent plaster batches with a single additive or none. Mixed additives are outside the baraita. -/

def common (sand : Nat) (straw : Nat) (eligible : Nat) := eligible=sand+straw

def judah (p : Person) (straw : Nat) (eligible : Nat) := p=«rabbi-yehudah-b-ilai» ∧ eligible=straw

theorem permittedCount (sand : Nat) (straw : Nat) (eligible : Nat) : common sand straw eligible → eligible-straw=sand ∧ (judah «rabbi-yehudah-b-ilai» straw eligible ↔ sand=0) := by
  unfold common judah at *
  grind

theorem remainingBatches (sand : Nat) (straw : Nat) (plain : Nat) (eligible : Nat) : judah «rabbi-yehudah-b-ilai» straw eligible → (2*(sand+straw+plain-eligible)>sand+straw+plain ↔ sand+plain>straw) := by
  unfold judah at *
  grind

end Talmud.PlasterMixtures
