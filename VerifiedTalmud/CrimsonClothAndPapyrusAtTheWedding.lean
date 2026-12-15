import VerifiedTalmud.Catalog
/-! 49b:7. The comparison is between gilded crimson cloth and a papyrus structure with optional ornaments. The baraita allows decorations on papyrus. The aligned explanation expressly includes gold. -/
namespace Talmud.CrimsonClothAndPapyrusAtTheWedding
open Catalog

def words : List String := ["תנא", "אף", "על", "חופת", "חתנים", "גזרו", "מאי", "חופת", "חתנים", "זהורית", "המוזהבות", "תניא", "נמי", "הכי", "אלו", "הן", "חופת", "חתנים", "זהורית", "המוזהבות", "אבל", "עושה", "פפירית", "ותולה", "בה", "כל", "מה", "שירצה"]

inductive Canopy where | gildedCrimson | papyrus (goldOrnament : Bool) deriving DecidableEq
abbrev allowed (c : Canopy) := c ≠ .gildedCrimson

theorem textualCase  :
    ((words.drop 14).take 6 = ["אלו", "הן", "חופת", "חתנים", "זהורית", "המוזהבות"]) ∧
    (¬ allowed .gildedCrimson) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    ((words.drop 20).take 8 = ["אבל", "עושה", "פפירית", "ותולה", "בה", "כל", "מה", "שירצה"]) ∧
    (allowed (.papyrus g) ∧ (allowed (.papyrus g) ↔ allowed (.papyrus false))) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.CrimsonClothAndPapyrusAtTheWedding
