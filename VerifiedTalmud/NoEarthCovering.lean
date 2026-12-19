import VerifiedTalmud.Catalog
/-! 3:6:3. No; a wall. A wall. -/
namespace Talmud.NoEarthCovering
open Catalog

def words : List String := ["לֹא", "יִסְכֹּךְ", "בֶּעָפָר", "אֲבָל", "עוֹשֵׂהוּ", "חַיִיץ.", "מַהוּ", "חַיִיץ.", "חָיַיץ", "לֵיהּ", "כְּמַה", "דְתֵימַר", "וְהוּא", "בוֹנֶה", "חַיִיץ."]

abbrev cover4566 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["לֹא", "יִסְכֹּךְ", "בֶּעָפָר", "אֲבָל", "עוֹשֵׂהוּ", "חַיִיץ."]) ∧
    (cover4566 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 2 = ["מַהוּ", "חַיִיץ."]) ∧
    (cover4566 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoEarthCovering
