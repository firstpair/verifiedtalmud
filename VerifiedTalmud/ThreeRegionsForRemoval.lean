import VerifiedTalmud.Catalog
/-! 9:2:1–2. The anonymous mishna divides each region into three; Rabbi Shimon says the threefold division applies only in Judea, all other regions being like the King’s Mountain. The first flag is Judea; the second Rabbi Shimon’s view. Rabbi Shimon of the Mishna is taken to be Rabbi Shimon bar Yoḥai. As long as wild animals find it in the field; when it is gone from the field, it must be removed from the house. The first flag is that wild animals still find it; the second feeding from the house. -/
namespace Talmud.ThreeRegionsForRemoval
open Catalog

def paragraph1 : List String := ["משנה:", "שָׁלֹשׁ", "אֲרָצוֹת", "לְבִיעוּר", "יְהוּדָה", "וְעֶבֶר", "הַיַּרְדֵּן", "וְגָלִיל.", "וְשָׁלֹשׁ", "שָׁלֹשׁ", "אֲרָצוֹת", "לְכָל", "אַחַת", "וְאַחַת.", "גָּלִיל", "הָעֶלְיוֹן", "וְגָלִיל", "הַתַּחְתּוֹן", "וְהָעֵמֶק.", "מִכְּפַר", "חֲנַנְיָה", "וּלְמַעֲלָן", "כָּל", "שֶׁאֵינָהּ", "מְגַדֵּל", "שִׁיקְמִין", "גָּלִיל", "הָעֶלְיוֹן.", "וּמִכְּפַר", "חֲנַנְיָה", "וּלְמַטָּן", "כָּל", "שֶׁהוּא", "מְגַדֵּל", "שִׁיקְמִין", "גָּלִיל", "הַתַּחְתּוֹן.", "וּתְחוּם", "טִבֵּרִיָּא", "וְהָעֵמֶק.", "וּבִיהוּדָה", "הָהָר", "הַשְּׁפֵלָה", "וְהַנֶּגֶב", "וּשְׁפֵילַת", "לוֹד", "כִשְׁפֵילַת", "הַדָּרוֹם", "וְהָהָר", "שֶׁלָּהּ", "כְּהַר", "הַמֶּלֶךְ.", "מִבֵּית", "חוֹרוֹן", "וְעַד", "הַיָּם", "מְדִינָה", "אַחַת.", "וְלָמָּה", "אָמְרוּ", "שָׁלֹשׁ", "אֲרָצוֹת", "שֶׁיְּהוּ", "אוֹכְלִין", "בְּכָל", "אַחַת", "וְאַחַת", "עַד", "שֶׁיִּכְלֶה", "הָאַחֲרוֹן", "שֶׁבָּהּ.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "לֹא", "אָמְרוּ", "שָׁלֹשׁ", "אֲרָצוֹת", "אֶלָּא", "בִיהוּדָה", "וּשְׁאָר", "כָּל", "הָאֲרָצוֹת", "כְּהַר", "הַמֶּלֶךְ.", "וְכָל", "הָאֲרָצוֹת", "כְּאַחַת", "לַזֵּיתִים", "וְלַתְּמָרִים."]
def paragraph2 : List String := ["הלכה:", "וְלִבְהֶמְתְּךָ", "וְלַחַיָּה", "אֲשֶׁר", "בְאַרְצֶךָ", "כו׳.", "כָּל", "זְמָן", "שֶחַיָּה", "אוֹכֶלֶת", "מִן", "הַשָּׂדֶה", "הַבְּהֵמָה", "אוֹכֶלֶת", "מִן", "הַבַּיִת.", "כָּלָה", "לַחַיָּה", "מִן", "הַשָּׂדֶה", "כָּלָה", "לִבְהֶמְתְּךָ", "מִן", "הַבַּיִת."]

def words : List String := paragraph1 ++ paragraph2
abbrev regionsFor (inJudea simeonView : Bool) : Nat := if simeonView && !inJudea then 1 else 3
abbrev mayFeed (wildFinds fromHouse : Bool) := !fromHouse || wildFinds

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 71).take 3 = ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 71).take 9 = ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "לֹא", "אָמְרוּ", "שָׁלֹשׁ", "אֲרָצוֹת", "אֶלָּא", "בִיהוּדָה"]) ∧
    (regionsFor j false = 3 ∧ regionsFor false true = 1 ∧ regionsFor true true = 3) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 106).take 7 = ["כָּלָה", "לַחַיָּה", "מִן", "הַשָּׂדֶה", "כָּלָה", "לִבְהֶמְתְּךָ", "מִן"]) ∧
    (mayFeed w true = w ∧ mayFeed w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ThreeRegionsForRemoval
