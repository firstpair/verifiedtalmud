import VerifiedTalmud.Catalog
/-! 2:7:4. The list holds the purposes the verse names: their animals, their property and all their living. Rebbi Abbahu cites it in the name of Rebbi Yose bar Hanina, whom the catalog lists as Rabbi Yose bar Hanina. With the same list: the land was given for the living, not for burial, so burial is not among its purposes and one does not bury in Levitic cities. -/
namespace Talmud.LeviticCitiesNotForBurial
open Catalog

def words : List String := ["וּמָנַיִין", "שֶׁלֹּא", "יְהוּ", "קוֹבִרִין", "בְּעָרֵי", "הַלְּוִיִּם.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה.", "וּמִגְרְשֵׁיהֶם", "יִהְיוּ", "לִבְהֶמְתָּם", "וְלִרְכוּשָׁם", "וּלְכֹל", "חַיָיתָם.", "לַחַיִים", "נִיתְּנוּ", "וְלֹא", "לִקְבוּרָה", "נִיתְּנוּ."]

abbrev givenFor : List String := ["animals", "property", "all their living"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 6).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 10).take 3 = ["יוֹסֵי", "בַּר", "חֲנִינָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 13).take 6 = ["וּמִגְרְשֵׁיהֶם", "יִהְיוּ", "לִבְהֶמְתָּם", "וְלִרְכוּשָׁם", "וּלְכֹל", "חַיָיתָם."]) ∧
    (givenFor.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 19).take 5 = ["לַחַיִים", "נִיתְּנוּ", "וְלֹא", "לִקְבוּרָה", "נִיתְּנוּ."]) ∧
    ("burial" ∉ givenFor ∧ "all their living" ∈ givenFor) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviticCitiesNotForBurial
