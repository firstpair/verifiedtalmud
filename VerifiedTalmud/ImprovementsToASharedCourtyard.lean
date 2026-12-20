import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3:7:1. Examine a ten-handbreadth enclosure and either a raised or sunken manure site as alternative improvements. Keep the chicken example separate. Use zero for an absent improvement. Under the mishna’s contrast for shared use, bringing them indoors is significant. Include Eleazar’s qualification about another person’s courtyard, discussed by Yose, assuming no separate permission there. -/
namespace Talmud.ImprovementsToASharedCourtyard
open Catalog

def words : List String := ["משנה:", "אֵילּוּ", "דְבָרִים", "שֶׁיֵּשׁ", "לָהֶם", "חֲזָקָה", "וְאֵילּוּ", "דְבָרִים", "שֶׁאֵין", "לָהֶם", "חֲזָקָה.", "הָיָה", "מַעֲמִיד", "בְּהֵמָה", "בֶחָצֵר", "תַּנּוּר", "וְכִירַיִם", "וְרֵיחַיִם", "וּמְגַדֵּל", "תַּרְנְגוֹלִין", "וְנוֹתֵן", "זִבְלוֹ", "בֶחָצֵר", "אֵינָהּ", "חֲזָקָה.", "אֲבָל", "עָשָׂה", "לִבְחֶמְתּוֹ", "מְחִיצָה", "גְּבוֹהָה", "י̇", "טְפָחִים", "וְכֵן", "לַתַּנּוּר", "וְכֵן", "לַכִּירַיִים", "וְכֵן", "לָרֵחַיִם.", "הִכְנִיס", "תַּרְנְגוֹלִין", "לְתוֹךְ", "הַבַּיִת", "וְעָשָׂה", "מָקוֹם", "לְזִבְלוֹ", "עָמוֹק", "ג̇", "אוֹ", "גָבוֹהַּ", "ג̇", "הֲרֵי", "זוֹ", "חֲזָקָה."]
def context3s7p2 : List String := ["הלכה:", "אֵילּוּ", "דְבָרִים", "שֶׁיֵּשׁ", "לָהֶן", "חֲזָקָה", "כול׳.", "אָמַר", "רִבִּי", "לָעְזָר.", "נָהֲגוּ", "הַשּׁוּתָפִין", "לִהְיוֹת", "מַתִּרִין", "זֶה", "לָזֶה", "בַּתַּרְנוֹגַלִּין.", "אָמַר", "רִבִּי", "יוֹסֵה.", "מַתְנִיתָא", "לֹא", "אָמְרָה", "כֵן.", "אֶלָּא", "שְׁנֵיהֶן", "אֲסוּרִין", "לְהַעֲמִיד", "רֵיחַיִם", "וְתַנּוּר", "וּלְגַדֵּל", "תַּרְנוֹגַלִּין.", "אָמַר", "רִבִּי", "לָעְזָר.", "גִּידֵּל", "תַּרְנָגַּלִּין", "בֶּחָצֶר", "שֶׁאֵינָהּ", "שֶׁלּוֹ", "הֲרֵי", "זוֹ", "חֲזָקָה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וְיֵאוּת.", "מַה", "נַפְשֵׁךְ.", "אִם", "יֵשׁ", "לוֹ", "רְשׁוּת", "לְגַדֵּל", "הֲרֵי", "זֶה", "גִידֵּל.", "אִם", "אֵין", "לוֹ", "רְשׁוּת", "לְגַדֵּל", "הֲרֵי", "זוֹ", "חֲזָקָה."]


def fixedSite (enclosure depth height : Nat) :=
  10 ≤ enclosure ∨ 3 ≤ depth ∨ 3 ≤ height
def birds (indoors anotherYard : Bool) := indoors || anotherYard

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context3s7p2.drop 7).take 3 = ["אָמַר", "רִבִּי", "לָעְזָר."]) else
  if p = «yose-courtyard-chickens» then decide ((context3s7p2.drop 17).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵה."]) else
  false

theorem physicalThreshold (e d h : Nat) :
    ((words.drop 26).take 6 = ["עָשָׂה", "לִבְחֶמְתּוֹ", "מְחִיצָה", "גְּבוֹהָה", "י̇", "טְפָחִים"] ∧
     (words.drop 42).take 11 = ["וְעָשָׂה", "מָקוֹם", "לְזִבְלוֹ", "עָמוֹק", "ג̇", "אוֹ", "גָבוֹהַּ", "ג̇", "הֲרֵי", "זוֹ", "חֲזָקָה."]) ∧
    (¬ fixedSite e d h ↔ e < 10 ∧ max d h < 3) := by
  refine ⟨by decide, ?_⟩
  unfold fixedSite
  omega

theorem differentPremises (i a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «yose-courtyard-chickens» = true ∧
     (context3s7p2.drop 37).take 6 = ["בֶּחָצֶר", "שֶׁאֵינָהּ", "שֶׁלּוֹ", "הֲרֵי", "זוֹ", "חֲזָקָה."] ∧
     (words.drop 18).take 2 = ["וּמְגַדֵּל", "תַּרְנְגוֹלִין"] ∧
     (words.drop 23).take 2 = ["אֵינָהּ", "חֲזָקָה."] ∧
     (words.drop 38).take 4 = ["הִכְנִיס", "תַּרְנְגוֹלִין", "לְתוֹךְ", "הַבַּיִת"]) ∧
    (birds i a ≠ birds i false ↔ i = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

end Talmud.ImprovementsToASharedCourtyard
