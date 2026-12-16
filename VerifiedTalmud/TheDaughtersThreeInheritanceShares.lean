import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8:2:1. Zelophehad’s own allotment contributes one. In Hepher’s estate the ordinary share and firstborn increment together make two. Count entitlements rather than equal land areas. For any positive personal allotment, adding a second ordinary share in Hepher’s estate gives less than doubling both sources together. -/
namespace Talmud.TheDaughtersThreeInheritanceShares
open Catalog

def words : List String := ["משנה:", "בְּנוֹת", "צְלָפְחָד", "נָטְלוּ", "שְׁלֹשָׁה", "חֲלָקִים", "בַּנַּחֲלָה", "חֵלֶק", "אֲבִיהֶן", "שֶׁהָיָה", "עִם", "יוֹצְאֵי", "מִצְרַיִם", "וְחֶלְקוֹ", "עִם", "אֶחָיו", "בְּנִכְסֵי", "חֵפֶר", "וְשֶׁהָיָה", "בְּכוֹר", "נוֹטֵל", "שְׁנֵי", "חֲלָקִים."]

abbrev estate998 (own ordinary premium : Nat) := own + (ordinary + premium)

def inPassage (p : Person) : Bool :=
  if p = «zelophehad» then decide ((words.drop 2).take 1 = ["צְלָפְחָד"]) else
  if p = «hepher-father-of-zelophehad» then decide ((words.drop 17).take 1 = ["חֵפֶר"]) else
  false

theorem textualCase  :
    (inPassage «zelophehad» = true ∧
     inPassage «hepher-father-of-zelophehad» = true ∧
     (words.drop 1).take 6 = ["בְּנוֹת", "צְלָפְחָד", "נָטְלוּ", "שְׁלֹשָׁה", "חֲלָקִים", "בַּנַּחֲלָה"] ∧
     (words.drop 7).take 16 = ["חֵלֶק", "אֲבִיהֶן", "שֶׁהָיָה", "עִם", "יוֹצְאֵי", "מִצְרַיִם", "וְחֶלְקוֹ", "עִם", "אֶחָיו", "בְּנִכְסֵי", "חֵפֶר", "וְשֶׁהָיָה", "בְּכוֹר", "נוֹטֵל", "שְׁנֵי", "חֲלָקִים."]) ∧
    (estate998 1 1 1 = 3 ∧ estate998 1 1 1 = 1 + 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (own share : Nat) :
    (inPassage «zelophehad» = true ∧
     inPassage «hepher-father-of-zelophehad» = true ∧
     (words.drop 18).take 5 = ["וְשֶׁהָיָה", "בְּכוֹר", "נוֹטֵל", "שְׁנֵי", "חֲלָקִים."]) ∧
    (0 < own → estate998 own share share < 2 * estate998 own share 0) := by
  refine ⟨by decide, ?_⟩
  unfold estate998
  omega

end Talmud.TheDaughtersThreeInheritanceShares
