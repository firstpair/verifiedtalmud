import VerifiedTalmud.Catalog
/-! 2:9:3. Locate Solomon in the direct speech rather than counting the earlier mention in the question. His name closes the first example immediately before the second. Check the three words before Solomon and before the Temple against each other, while distinguishing the gifts themselves. -/
namespace Talmud.DavidPairedReliefs
open Catalog

def words : List String := ["עַל", "הַשְּׁבִיעִית.", "מִשּׁוּם", "סוּמָּכוֹס", "אָמְרוּ.", "בָּרוּךְ", "מַשְׁפִּיל", "רָמִים.", "נִיחָא", "שְׁלֹמֹה.", "דִּכְתִיב", "בֵּיהּ", "בָּנֹה", "בָנִיתִי", "בֵּית", "זְבוּל", "לָךְ.", "דָּוִד", "לָמָּה.", "עַל", "יְדֵי", "שֶׁבִּיקֵּשׁ", "לַעֲמוֹד", "עַל", "מִנְיָינָן", "שֶׁלְיִשְׂרָאֵל.", "אָמַר", "רִבִּי", "אַבָּהוּ", "כָּתוּב", "בְּקָרְאִי", "עֲנֵנִי", "אֱלֹהֵי", "צִדְקִי", "בַּצָּר", "הִרְחַבְתָּ", "לִּי.", "אָמַר", "דָּוִד", "לִפְנֵי", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא.", "רִבּוֹן", "הָעוֹלָמִים.", "כָּל", "צָרָה", "שֶׁהָיִיתִי", "נִכְנַס", "לָהּ", "אַתָּה", "הָיִיתָה", "מַרְחִיבָהּ", "לִי.", "נִכְנַסְתִּי", "לְצָרָתָהּ", "שֶׁלְבַּת", "שֶׁבַע", "וְנָתַתָּ", "לִי", "אֶת", "שְׁלֹמֹה.", "נִכְנַסְתִּי", "לְצָרָתָן", "שֶׁלְיִשְׂרָאֵל", "וְנָתַתָּ", "לִי", "אֶת", "בֵּית", "הַמִּקְדָּשׁ."]

def firstTrouble : Nat := 54
def son : Nat := 61
def secondTrouble : Nat := 62
def temple : Nat := 68

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 17).take 1 = ["דָּוִד"]) else
  if p = «king-solomon» then decide ((words.drop 9).take 1 = ["שְׁלֹמֹה."]) else
  if p = «rabbi-abahu» then decide ((words.drop 28).take 1 = ["אַבָּהוּ"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 26).take 3 = ["אָמַר", "רִבִּי", "אַבָּהוּ"] ∧
     (words.drop 37).take 2 = ["אָמַר", "דָּוִד"] ∧
     (words.drop 54).take 8 = ["נִכְנַסְתִּי", "לְצָרָתָהּ", "שֶׁלְבַּת", "שֶׁבַע", "וְנָתַתָּ", "לִי", "אֶת", "שְׁלֹמֹה."]) ∧
    (firstTrouble < son ∧ son + 1 = secondTrouble ∧ secondTrouble < temple) := by
  refine ⟨by decide, ?_⟩
  unfold firstTrouble son secondTrouble temple
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 62).take 8 = ["נִכְנַסְתִּי", "לְצָרָתָן", "שֶׁלְיִשְׂרָאֵל", "וְנָתַתָּ", "לִי", "אֶת", "בֵּית", "הַמִּקְדָּשׁ."]) ∧
    ((words.drop (son-3)).take 3 = (words.drop (temple-3)).take 3 ∧ words[son]? ≠ words[temple]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DavidPairedReliefs
