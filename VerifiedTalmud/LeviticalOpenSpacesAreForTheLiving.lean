import VerifiedTalmud.Catalog
/-! 5:3:5. The flags mark a Levitical city and its open spaces; burial is excluded there. Rebbi Abbahu reports it in the name of Rebbi Yose bar Ḥanina: “for their animals … and all their lives”, given for the living, not for graves. -/
namespace Talmud.LeviticalOpenSpacesAreForTheLiving
open Catalog

def words : List String := ["וּמָנַיִין", "שֶׁלֹּא", "הָיוּ", "קוֹבִרִין", "בִּתְחוּם", "עָרֵי", "הַלְּוִיִּם.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵה", "בֶּן", "חֲנִינָה.", "וּמִגְרְשֵׁיהֶם", "יִהְיוּ", "לִבְהֶמְתָּם", "וּלְכֹל", "חַיָיתָם.", "לַחַיִים", "נִיתְּנוּ.", "לֹא", "נִיתְּנוּ", "לִקְבֻרוֹת."]

abbrev mayBury (leviticalCity : Bool) (openSpace : Bool) : Bool := !(leviticalCity && openSpace)
abbrev source (p : Person) : Option Person := if p = «rabbi-abahu» then some «rabbi-yose-b-chanina» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 7).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 10).take 4 = ["רִבִּי", "יוֹסֵה", "בֶּן", "חֲנִינָה."]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 7 = ["וּמָנַיִין", "שֶׁלֹּא", "הָיוּ", "קוֹבִרִין", "בִּתְחוּם", "עָרֵי", "הַלְּוִיִּם."]) ∧
    (mayBury c s = false ↔ (c = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 19).take 5 = ["לַחַיִים", "נִיתְּנוּ.", "לֹא", "נִיתְּנוּ", "לִקְבֻרוֹת."]) ∧
    (source «rabbi-abahu» = some «rabbi-yose-b-chanina») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviticalOpenSpacesAreForTheLiving
