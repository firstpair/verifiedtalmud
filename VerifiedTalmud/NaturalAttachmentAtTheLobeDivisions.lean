import VerifiedTalmud.Catalog
import VerifiedTalmud.LungSealedByWall
/-! 48a:7. Apply the location distinction from Rav Yosef bar Minyumi’s report of Rav Naḥman in 48a:6. The answer identifies the natural attachment with the region of the lobe divisions. Hold the covering condition fixed. The subsequent qualification about adherence in the flesh is outside this comparison. -/
namespace Talmud.NaturalAttachmentAtTheLobeDivisions
open Catalog

def words : List String := ["והיכא", "מקום", "רביתא", "חיתוכי", "דאוני"]

abbrev wall1631 := Talmud.LungSealedByWall.kosher
def inPassage (p : Person) : Bool := [«rav-yosef-bar-minyumi»,«rav-nachman-b-yaakov»].contains p

theorem textualCase (divisions : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 5 = ["והיכא", "מקום", "רביתא", "חיתוכי", "דאוני"]) ∧
    (wall1631 true divisions = true ↔ divisions = true) := by
  refine ⟨by decide, ?_⟩
  cases divisions <;> decide

theorem consequence (s a b : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 2 = ["חיתוכי", "דאוני"]) ∧
    (wall1631 s a ≠ wall1631 s b ↔ s = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> cases b <;> decide

end Talmud.NaturalAttachmentAtTheLobeDivisions
