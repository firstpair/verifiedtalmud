import VerifiedTalmud.Catalog
/-! 6:3:6. Count the word in the citation, its repetition as a heading and its application to Uriah. The second image in the verse precedes the first gloss. The reference to Uriah precedes the second gloss. -/
namespace Talmud.DavidPsalmPairing
open Catalog

def words : List String := ["בֵּית", "הַסְּקִילָה", "הָיָה", "גָבוֹהַּ", "כול׳.", "מַעֲשֶׂה", "בְחָסִיד", "אֶחָד", "שֶׁהָיָה", "מְהַלֵּךְ", "בַּדֶּרֶךְ", "וְרָאָה", "שְׁנֵי", "בְנֵי", "אָדָם", "נִזְקָקִין", "לְכַלְבָּה.", "אָמְרִין.", "נָן", "יָדְעִין", "דּוּ", "גַּבְרָא", "חֲסִידָא", "אֲזִיל", "וּמַסְהִיד", "עֲלָן", "וּמָרָן", "דָּוִד", "קְטִיל", "לָן.", "אֶלָּא", "נַיקְדִּמֵיהּ", "וְנִיסְהוֹד", "עֲלוֹי.", "אַסְהִידוּ", "עֲלֵיהּ.", "וְנִגְמַר", "דִּינוֹ", "לֵיהָרֵג.", "הוּא", "שֶׁדָּוִד", "אָמַר.", "הַצִּילָה", "מֵחֶרֶב", "נַפְשִׁי", "מִיַּד", "כֶּלֶב", "יְחִידָתִי.", "מֵחֶרֶב.", "מֵחֶרֶב", "אוּרִיָּה.", "מִכֶּלֶב.", "מִכַּלְבּוֹ", "שֶׁלְּחָסִיד."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 43).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 27).take 1 = ["דָּוִד"]) else
  if p = «uriah-the-hittite» then decide ((words.drop 50).take 1 = ["אוּרִיָּה."]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     inPassage «uriah-the-hittite» = true ∧
     (words.drop 42).take 6 = ["הַצִּילָה", "מֵחֶרֶב", "נַפְשִׁי", "מִיַּד", "כֶּלֶב", "יְחִידָתִי."] ∧
     (words.drop 48).take 3 = ["מֵחֶרֶב.", "מֵחֶרֶב", "אוּרִיָּה."]) ∧
    (hits.length = 3 ∧ hits.reverse.headD 0 + 1 = 50) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     inPassage «uriah-the-hittite» = true ∧
     (words.drop 51).take 3 = ["מִכֶּלֶב.", "מִכַּלְבּוֹ", "שֶׁלְּחָסִיד."]) ∧
    (hits.headD 0 < 46 ∧ 46 < hits.reverse.headD 0 ∧ 50 < 52) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DavidPsalmPairing
