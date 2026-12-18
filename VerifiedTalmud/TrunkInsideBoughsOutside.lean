import VerifiedTalmud.Catalog
/-! 12b:3. The flag says whether the trunk is inside. He stands inside. -/
namespace Talmud.TrunkInsideBoughsOutside
open Catalog

def words : List String := ["אלא", "גבי", "ערי", "מקלט", "בשלמא", "עיקרו", "בחוץ", "ונופו", "בפנים", "כי", "היכי", "דבנופו", "לא", "מצי", "קטיל", "ליה", "בעיקרו", "נמי", "לא", "מצי", "קטיל", "ליה", "אלא", "עיקרו", "בפנים", "ונופו", "בחוץ", "כי", "היכי", "דבנופו", "מצי", "קטיל", "ליה", "בעיקרו", "נמי", "מצי", "קטיל", "ליה", "הא", "גואי", "קאי"]

abbrev protected3355 (trunkInside : Bool) : Bool := trunkInside

theorem textualCase  :
    ((words.drop 0).take 9 = ["אלא", "גבי", "ערי", "מקלט", "בשלמא", "עיקרו", "בחוץ", "ונופו", "בפנים"]) ∧
    (protected3355 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 3 = ["הא", "גואי", "קאי"]) ∧
    (protected3355 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrunkInsideBoughsOutside
