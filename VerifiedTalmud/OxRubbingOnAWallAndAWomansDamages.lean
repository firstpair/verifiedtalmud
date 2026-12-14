import VerifiedTalmud.Catalog
/-! 4:6:1–2. The first flag says the ox meant to kill this victim; the second that it was rubbing on a wall that fell. The mishna frees him in both cases. “A man or a woman” teaches that a woman, like a man, leaves her damages to her sons, and the husband does not inherit them; Reish Lakish says Rebbi Hoshaia, father of the Mishnah, explained it so. -/
namespace Talmud.OxRubbingOnAWallAndAWomansDamages
open Catalog

def paragraph1 : List String := ["משנה:", "שׁוֹר", "שֶׁהָיָה", "מִתְחַכֵּךְ", "בַּכּוֹתֶל", "וְנָפַל", "עַל", "הָאָדָם", "נִתְכַּוֵון", "לַהֲרוֹג", "אֶת", "הַבְּהֵמָה", "וְהָרַג", "אֶת", "הָאָדָם", "לַנָּכְרִי", "וְהָרַג", "בֶּן", "יִשְׂרָאֵל", "לַנְּפָלִים", "וְהָרַג", "בֶּן", "קַיָימָא", "פָּטוּר."]
def paragraph2 : List String := ["הלכה:", "שׁוֹר", "שֶׁהָיָה", "מִתְחַכֵּךְ", "בַּכּוֹתֶל", "כול׳.", "וְאִישׁ", "כִּי", "יַכֶּה", "כָּל", "נֶפֶשׁ", "אָדָם.", "לְהָבִיא", "אֶת", "הַמַּכֶּה", "וְיֵשׁ", "בּוֹ", "כְּדֵי", "לְהָמִית.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "בּוֹ", "כְּדֵי", "לְהָמִית.", "אָמַר", "רִבִּי", "לָא.", "וַאֲפִילוּ", "יֵשׁ", "בּוֹ", "כְּדֵי", "לְהָמִית", "וּבָא", "אַחֵר", "וְהֵמִית", "הַמֵּמִית", "חַיָיב.", "וְהֵמִית", "אִישׁ", "אוֹ", "אִשָּׁה.", "מַה", "הָאִישׁ", "מוֹרִישׁ", "נְזָקָיו", "לְבָנָיו", "אַף", "אִשָּׁה", "מוֹרֶשֶׁת", "נְזָקֶיהָ", "לְבָנֶיהָ.", "וְאֵין", "הַבַּעַל", "יוֹרֵשׁ", "אֶת", "אִשְׁתּוֹ.", "אָמַר", "רֵישׁ", "לָקִישׁ.", "כָּךְ", "פֵּירְשָׁהּ", "רִבִּי", "הוֹשַׁעְיָה", "אֲבִי", "הַמִּשְׁנָה.", "בַּכּוֹפֶר", "שֶׁלְּאַחַר", "מִיתָה", "שָׁנוּ."]

def words : List String := paragraph1 ++ paragraph2
abbrev oxOwnerPays (intendedThisVictim rubbingOnWall : Bool) : Bool := intendedThisVictim && !rubbingOnWall
abbrev inheritsDamages (isSon isHusband : Bool) : Bool := isSon && !isHusband

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 82).take 3 = ["אָמַר", "רֵישׁ", "לָקִישׁ."]) else
  if p = «rebbi-hoshaia-the-father-of-the-mishnah» then decide ((words.drop 87).take 4 = ["רִבִּי", "הוֹשַׁעְיָה", "אֲבִי", "הַמִּשְׁנָה."]) else
  false

theorem textualCase (r i : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rebbi-hoshaia-the-father-of-the-mishnah» = true ∧
     (words.drop 8).take 7 = ["נִתְכַּוֵון", "לַהֲרוֹג", "אֶת", "הַבְּהֵמָה", "וְהָרַג", "אֶת", "הָאָדָם"]) ∧
    (oxOwnerPays false r = false ∧ oxOwnerPays i true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rebbi-hoshaia-the-father-of-the-mishnah» = true ∧
     (words.drop 72).take 5 = ["אַף", "אִשָּׁה", "מוֹרֶשֶׁת", "נְזָקֶיהָ", "לְבָנֶיהָ."]) ∧
    (inheritsDamages true false = true ∧ inheritsDamages s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OxRubbingOnAWallAndAWomansDamages
