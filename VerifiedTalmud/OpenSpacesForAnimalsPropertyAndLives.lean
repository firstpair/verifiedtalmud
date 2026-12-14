import VerifiedTalmud.Catalog
/-! 5:3:4. Uses numbered 0 animals, 1 property, 2 lives (“their animals, their property, and their lives”); burial is none of the three. This parallels Jerusalem Eruvin 5:3. In the name of Rebbi Yose bar Ḥanina. -/
namespace Talmud.OpenSpacesForAnimalsPropertyAndLives
open Catalog

def words : List String := ["וּמְנַיִין", "שֶׁלֹּא", "הָיוּ", "קוֹבְרִין", "בְּעָרֵי", "הַלְּוִיִּם.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה.", "וּמִגְרְשֵׁיהֶם", "יִהְיוּ", "לִבְהֶמְתָּם", "וְלִרְכוּשָׁם", "וּלְכָל", "חַיָיתָם.", "לִבְהֶמְתָּם", "וְּלְחַיָיתָם", "נִיתְּנוּ", "וְלֹא", "נִיתְּנוּ", "לִקְבוּרָה."]

abbrev uses : Nat := 3
abbrev forBurial (use : Nat) : Bool := decide (use ≥ uses)
abbrev source (p : Person) : Option Person := if p = «rabbi-abahu» then some «rabbi-yose-b-chanina» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 6).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 9).take 4 = ["רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 19).take 6 = ["לִבְהֶמְתָּם", "וְּלְחַיָיתָם", "נִיתְּנוּ", "וְלֹא", "נִיתְּנוּ", "לִקְבוּרָה."]) ∧
    (uses = 3 ∧ forBurial 0 = false ∧ forBurial 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 6).take 7 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה."]) ∧
    (source «rabbi-abahu» = some «rabbi-yose-b-chanina») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpenSpacesForAnimalsPropertyAndLives
