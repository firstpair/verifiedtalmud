import VerifiedTalmud.Catalog
/-! 4:2:1–3. The flags record whether the child’s mother and father are known. Count each parent as one witness, as the passage does once the child has been taken in. -/
namespace Talmud.SilencedChildAndFoundling
open Catalog

def paragraph1 : List String := ["משנה:", "וְאֵי", "זֶהוּ", "שְׁתוּקֵי.", "כָּל", "שֶׁהוּא", "מַכִּיר", "אֶת", "אִמּוֹ", "וְאֵינוֹ", "מַכִּיר", "אֶת", "אָבִיו.", "וַאֲסוּפֵי", "כָּל", "שֶׁנֶּאֱסַף", "מִן", "הַשּׁוּק", "וְאֵינוֹ", "מַכִּיר", "לֹא", "אֶת", "אָביו", "וְלֹא", "אֶת", "אִמּוֹ.", "אַבָּא", "שָָׁאוּל", "הָיָה", "קוֹרֵא", "לִשְׁתוּקֵי", "בְּדוּקֵי."]
def paragraph2 : List String := ["הלכה:", "וְאֵי", "זֶהוּ", "שְׁתוּקֵי", "כול׳.", "מָהוּ", "בְּדוּקִי.", "בְּדוֹק", "אַחֲרָיו."]
def paragraph3 : List String := ["אַחֲוֵי", "דְּרִבִּי", "יְהוּדָה", "בַּר", "זַבְדִּי", "בְשֵׁם", "רִבִּי.", "תִּינּוֹק", "כָּל", "זְמַן", "שֶׁהוּא", "מוּשְׁלָךְ", "בַּשּׁוּק", "אוֹ", "אָבִיו", "אוֹ", "אִמּוֹ", "מֵעִידִין", "עָלָיו.", "נֶאֱסַף", "מִן", "הַשּׁוּק", "צָרִיךְ", "שְׁנֵי", "עֵדִים.", "אָבִיו", "וְאִמּוֹ", "כִּשְׁנֵי", "עֵדִים", "הֵן.", "רַבָּנִין", "דְּקַיְסָרִין", "בְּשֵׁם", "רַב", "חִסְדָּא.", "הָדָא", "דְאַתְּ", "אָמַר", "בְּתִינּוֹק", "שֶׁאֵינוֹ", "מַרְגִּיעַ.", "אֲבָל", "בְּתִינּוֹק", "שֶׁהוּא", "מַרְגִּיעַ", "צָרִיךְ", "שְׁנֵי", "עֵדִים.", "וְאָבִיו", "וְאִמּוֹ", "כִּשְׁתֵּי", "עֵדִים", "הֵן.", "וְאַתְיָיא", "כְּהַהִיא", "דְּאָמַר", "רִבִּי", "יַנַּאי.", "עֲגָלִים", "וְסַיָיחִין", "הַמְקַפְּצִין", "אֵין", "לָהֶן", "חֲזָקָה."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev shetuki (knowsMother knowsFather : Bool) := knowsMother && !knowsFather

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 26).take 2 = ["אַבָּא", "שָָׁאוּל"]) else
  if p = «rav-chisda» then decide ((words.drop 74).take 2 = ["רַב", "חִסְדָּא."]) else
  if p = «rabbi-yannai» then decide ((words.drop 97).take 2 = ["רִבִּי", "יַנַּאי."]) else
  if p = «rebbi-abba-the-brother-of-rebbi-jehudah-b-zavdi» then decide ((words.drop 41).take 5 = ["אַחֲוֵי", "דְּרִבִּי", "יְהוּדָה", "בַּר", "זַבְדִּי"]) else
  false

theorem textualCase (m f : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rebbi-abba-the-brother-of-rebbi-jehudah-b-zavdi» = true ∧
     (words.drop 4).take 9 = ["כָּל", "שֶׁהוּא", "מַכִּיר", "אֶת", "אִמּוֹ", "וְאֵינוֹ", "מַכִּיר", "אֶת", "אָבִיו."]) ∧
    (shetuki m f = true ↔ m = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence (f m : Nat) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rebbi-abba-the-brother-of-rebbi-jehudah-b-zavdi» = true ∧
     (words.drop 60).take 6 = ["נֶאֱסַף", "מִן", "הַשּׁוּק", "צָרִיךְ", "שְׁנֵי", "עֵדִים."] ∧
     (words.drop 66).take 5 = ["אָבִיו", "וְאִמּוֹ", "כִּשְׁנֵי", "עֵדִים", "הֵן."]) ∧
    (f = 1 → m = 1 → f + m = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SilencedChildAndFoundling
