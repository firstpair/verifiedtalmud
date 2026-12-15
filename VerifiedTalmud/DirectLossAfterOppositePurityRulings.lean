import VerifiedTalmud.Catalog
/-! 28b:11. By bringing the pure item into contact with the creeping animal the judge affects the item itself. The flag selects the direction of the erroneous ruling. A mistaken declaration of purity leads to mixing with other produce. Here the loss extends to the produce that was previously pure. -/
namespace Talmud.DirectLossAfterOppositePurityRulings
open Catalog

def words : List String := ["טימא", "את", "הטהור", "דאגע", "בהו", "שרץ", "טיהר", "את", "הטמא", "שעירבן", "עם", "פירותיו:"]

abbrev damaged (wronglyDeclaredPure : Bool) := if wronglyDeclaredPure then "other produce" else "original item"

theorem textualCase  :
    ((words.drop 0).take 6 = ["טימא", "את", "הטהור", "דאגע", "בהו", "שרץ"]) ∧
    (damaged false = "original item") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["טיהר", "את", "הטמא", "שעירבן", "עם", "פירותיו:"]) ∧
    (damaged true = "other produce" ∧ damaged true ≠ damaged false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DirectLossAfterOppositePurityRulings
