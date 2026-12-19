import VerifiedTalmud.Catalog
/-! 5:10:3. Asked. What stains. -/
namespace Talmud.WineResidueMeaning
open Catalog

def words : List String := ["מָהוּ", "עֲקֶבֶת", "יַיִן.", "בְּהַהוּא", "דִּמְלַכְלֵךְ.", "כְּמַה", "דְתֵימַר", "עֲקוּבָּה", "מִדָּם."]

abbrev residue3898 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מָהוּ", "עֲקֶבֶת", "יַיִן."]) ∧
    (residue3898 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["בְּהַהוּא", "דִּמְלַכְלֵךְ."]) ∧
    (residue3898 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineResidueMeaning
