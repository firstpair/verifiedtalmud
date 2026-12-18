import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 60b:6. The first flag says the seeds were planted, the second that their owner prayed for rain. He planted, and they did not sprout. He prayed, rain came and they sprouted; he said this is Rav Asi’s teaching that plants waited for Adam’s prayer. -/
namespace Talmud.GardenThatSproutedAfterPrayer
open Catalog

def words : List String := ["רב", "נחמן", "בר", "פפא", "הויא", "ליה", "ההיא", "גינתא", "שדי", "ביה", "ביזרני", "ולא", "צמח", "בעא", "רחמי", "אתא", "מיטרא", "וצמח", "אמר", "היינו", "דרב", "אסי:"]

abbrev sprouts (planted prayed : Bool) : Bool := planted && prayed

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 20).take 2 = ["דרב", "אסי:"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-nahman-b-pappa» then decide ((words.drop 0).take 4 = ["רב", "נחמן", "בר", "פפא"]) else
  false

theorem textualCase  :
    (participant «rav-nahman-b-pappa» = true) ∧
    ((inPassage «rav-assi» = true ∧
     (words.drop 8).take 5 = ["שדי", "ביה", "ביזרני", "ולא", "צמח"]) ∧
    (sprouts true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rav-nahman-b-pappa» = true) ∧
    ((inPassage «rav-assi» = true ∧
     (words.drop 13).take 5 = ["בעא", "רחמי", "אתא", "מיטרא", "וצמח"]) ∧
    (sprouts true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GardenThatSproutedAfterPrayer
