import VerifiedTalmud.Catalog
/-! 1:2:31–32. The ear heard at Sinai; the second flag is the taking of another master. Rabbi Eliezer ben Yaakov, who explains the door, is not identified among his namesakes. Count one at the end of the sixth year and one at the start of the seventh. -/
namespace Talmud.EarThatHeardAtSinai
open Catalog

def paragraph31 : List String := ["תַּנֵּי.", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר.", "וְלָמָּה", "אֶל", "הַדֶּלֶת.", "שֶׁעַל", "יְדֵי", "דֶּלֶת", "יָצְאוּ", "מֵעַבְדּוּת", "לַחֵירוּת.", "שָׁאֲלוּ", "הַתַּלְמִידִים", "אֶת", "רַבָּן", "יוֹחָנָן", "בֶּן", "זַכַּאי.", "מָה", "רָאָה", "הָעֶבֶד", "הַזֶּה", "לִירָצַע", "בְּאָזְנוֹ", "יוֹתֵר", "מִכָּל", "אֵיבָרָיו.", "אָמַר", "לָהֶן.", "אוֹזֶן", "שֶׁשָּׁמְעָה", "מֵהַר", "סִינַי", "לֹא", "יִהְיֶה", "לְךָ", "אֱלֹהִים", "אֲחֵרִים", "עַל", "פָּנָי", "וּפִירְקָה", "מֵעָלֶיהָ", "עוֹל", "מַלְכוּת", "שָׁמַיִם", "וְקִיבְּלָה", "עָלֶיהָ", "עוֹל", "בָּשָׂר", "וְדָם.", "אוֹזֶן", "שֶׁשָּׁמְעָה", "לִפְנֵי", "הַר", "סִינַי", "כִּי", "לִי", "בְּנֵי", "יִשְׂרָאֵל", "עֲבָדִים.", "וְהָלַךְ", "זֶה", "וְקָנָה", "אָדוֹן", "אַחֵר.", "לְפִיכָךְ", "תָּבוֹא", "הָאוֹזֶן", "וְתֵירָצַע.", "לְפִי", "שֶׁלֹּא", "שָׁמַר", "מַה", "שֶׁשָּׁמְעָה", "אָזְנוֹ."]
def paragraph32 : List String := ["אָזְנוֹ.", "מָה", "אָזְנוֹ", "שֶׁנֶּאֱמַר", "לְהַלָּן", "יְמָנִית", "אַף", "כָּאן", "יְמָנִית.", "וְאִם", "אָמוֹר", "יֹאמַר", "הָעֶבֶד.", "שְׁתֵּי", "אֲמִירוֹת.", "אַחַת", "בְּסוֹף", "שֶׁשׁ", "וְאַחַת", "בִּתְחִילַּת", "שֶׁבַע.", "אַחַת", "בְּסוֹף", "שֶׁשׁ.", "עַד", "שֶׁהוּא", "בָּעֲבוֹדָתוֹ.", "וְאַחַת", "בִּתְחִילַּת", "שֶׁבַע.", "לֹא", "אֵצֵא", "חָפְשִׁי.", "אָהַבְתִּי", "אֶת", "אֲדוֹנִי", "אֶת", "אִשְׁתִּי", "וְאֶת", "בָּנָיי.", "מְלַמֵּד", "שֶׁאֵינוֹ", "נִרְצַע", "עַד", "שֶׁיְּהֵא", "לוֹ", "אִשָּׁה", "וּבָנִים", "וּלְרַבּוֹ", "אִשָּׁה", "וּבָנִים.", "עַד", "שֶׁיְּהֵא", "אוֹהֵב", "אֶת", "רַבּוֹ", "וְרַבּוֹ", "אוֹהֲבוֹ.", "עַד", "שֶׁיִּתְבָּרְכוּ", "הַנְּכָסִים", "עַל", "יָדָיו.", "שֶׁנֶּאֱמַר", "כִּי", "טוֹב", "לוֹ", "עִמָּךְ."]

def words : List String := paragraph31 ++ paragraph32
abbrev pierced (heardAtSinai tookAnotherMaster : Bool) := heardAtSinai && tookAnotherMaster

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 18).take 4 = ["רַבָּן", "יוֹחָנָן", "בֶּן", "זַכַּאי."]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 33).take 4 = ["אוֹזֶן", "שֶׁשָּׁמְעָה", "מֵהַר", "סִינַי"]) ∧
    (pierced true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (sixth seventh : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 92).take 8 = ["שְׁתֵּי", "אֲמִירוֹת.", "אַחַת", "בְּסוֹף", "שֶׁשׁ", "וְאַחַת", "בִּתְחִילַּת", "שֶׁבַע."]) ∧
    (sixth = 1 → seventh = 1 → sixth + seventh = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EarThatHeardAtSinai
