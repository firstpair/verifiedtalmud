import VerifiedTalmud.Catalog
/-! 3:7:1–2. The first flag marks coins given to young children, the second a deposit given in the market place. A regular deposit given to children makes him liable. Same flags. In the market no one takes it on as a deposit, so he is not liable. Taken to be rabbi-yose-b-zevida, the Amora, by the project’s convention. -/
namespace Talmud.ChildrenInTheMarketplace
open Catalog

def paragraph1 : List String := ["משנה:", "הַמַּפְקִיד", "מָעוֹת", "אֵצֶל", "חֲבֵירוֹ", "צְרָרָן", "וְהִפְשִׁילָן", "לַאֲחוֹרָיו", "אוֹ", "שֶׁמְּסָרָן", "לִבְנוֹ", "אוֹ", "לְבִתּוֹ", "הַקְּטַנִּים", "וְנָעַל", "בִּפְנֵיהֶן", "שֶׁלֹּא", "כָרָאוּי", "חַיָיב", "שֶׁלֹּא", "שָׁמַר", "כְּדֶרֶךְ", "הַשּׁוֹמְרִין", "וְאִם", "שָׁמַר", "כְּדֶרֶךְ", "הַשּׁוֹמְרִים", "פָּטוּר."]
def paragraph2 : List String := ["הלכה:", "הַמַּפְקִיד", "מָעוֹת", "אֵצֶל", "חֲבֵירוֹ", "כול׳.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וְתִשְׁמַע", "מִינָּהּ.", "בַּר", "נַשׁ", "דִּיהַב", "לְחַבְרֵיהּ", "פליטורין", "בַּשּׁוּקָא.", "מְסָרָן", "לִבְנוֹ", "וּבִתּוֹ", "הַקְּטַנִּים", "נִגְנְבוּ", "אוֹ", "אָבְדוּ", "פָּטוּר", "מִלְּשַׁלֵּם.", "שֶׁאֲנִי", "אוֹמֵר.", "לֹא", "עַל", "דַּעַת", "פליטורין", "בַּשּׁוּק."]

def words : List String := paragraph1 ++ paragraph2
abbrev liable (handedToChildren inMarket : Bool) : Bool := handedToChildren && !inMarket

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 34).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 8).take 6 = ["אוֹ", "שֶׁמְּסָרָן", "לִבְנוֹ", "אוֹ", "לְבִתּוֹ", "הַקְּטַנִּים"]) ∧
    (liable true false = true ∧ liable false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 56).take 5 = ["לֹא", "עַל", "דַּעַת", "פליטורין", "בַּשּׁוּק."]) ∧
    (liable c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ChildrenInTheMarketplace
