import VerifiedTalmud.Catalog
/-! 6:5:4. Count a blessing before and one after. A food subordinate to the meal receives neither in this model. Rav Huna answers Rav Ḥiyya bar Ashi that the dates were the main part of his meal. -/
namespace Talmud.DatesAsMainOfMeal
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "חֲנִינָא", "בַּר", "סִיסַיי", "הֲוּן", "אִילֵּין", "דִּנְשִׂיָיא", "מְשַׁלְּחִין", "לֵיהּ", "נִיקָלַוְוסִין", "וַהֲוָה", "שְׁבַק", "לוֹן", "בָּתָר", "מְזוֹנֵיהּ", "וּמְבָרֵךְ", "עֲלֵיהֶן", "תְּחִילָּה", "וְסוֹף.", "רַב", "חוּנָה", "אָכַל", "תְּמָרִין", "עִם", "פִּיסָּתֵיהּ.", "אָמַר", "לֵיהּ", "רַב", "חִיָיא", "בַּר", "אַשִּׁי", "פְּלִיג", "אַתּ", "עַל", "רַבָּךְ", "שׁוֹבְקִין", "בָּתָר", "מְזוֹנָךְ", "וְאַתְּ", "מְבָרֵךְ", "עֲלֵיהֶן", "תְּחִילָּה", "וְסוֹף.", "אֲמַר", "לֵיהּ", "אִינִּין", "אִנִּין", "עִיקָּר", "נְגִיסָּתִי.", "רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵי", "סָלְקוּן", "לְמִישְׁתִּיתֵיהּ", "דְּרִבִּי", "חֲנִינָא", "עֵנְתָּנָיָיה", "אַפִּיק", "קוֹמֵיהוֹן", "פַּת", "הַבָּאָה", "בְכִיסְנִין", "לְאַחַר", "הַמָּזוֹן.", "אָמְרִין", "נִישְׁבּוֹק", "אוּלְפָּנָה", "וְנֵיתֵי", "לָן", "לְמַתְנִיתָא.", "דְּתַנִּי", "רִבִּי", "מָנָא", "אָמַר", "מִשּׁוּם", "רִבִּי", "יוּדָה", "שֶׁאָמַר", "מִשּׁוּם", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי", "פַּת", "הַבָּאָה", "כִּיסְנִין", "לְאַחַר", "הַמָּזוֹן", "טְעוּנָה", "בְרָכָה", "לְפָנֶיהָ", "וּלְאַחֲרֶיהָ.", "אָמְרֵי", "מִכֵּיוָן", "דְּהֵן", "יְחִידָיֵי", "וְרַבָּנָן", "פְּלִיגִין", "עֲלוֹי", "נַעֲבִיד", "כְּרַבָּנָן."]

abbrev blessings (main : Bool) : Nat := if main then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 21).take 1 = ["חוּנָה"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 29).take 3 = ["חִיָיא", "בַּר", "אַשִּׁי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 16).take 4 = ["וּמְבָרֵךְ", "עֲלֵיהֶן", "תְּחִילָּה", "וְסוֹף."]) ∧
    (blessings m = 2 ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 46).take 4 = ["אִינִּין", "אִנִּין", "עִיקָּר", "נְגִיסָּתִי."]) ∧
    (blessings a = blessings b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DatesAsMainOfMeal
