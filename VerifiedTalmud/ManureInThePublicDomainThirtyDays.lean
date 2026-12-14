import VerifiedTalmud.Catalog
/-! 10:5:2. The first flag selects Rebbi Jehudah’s view; the second says it is the season for carrying out manure; the number counts the days it lies there. The first tanna allows unloading only to remove it at once. In the manure season it may lie thirty days to be crushed by people and animals, a condition on which Joshua gave Israel the land. -/
namespace Talmud.ManureInThePublicDomainThirtyDays
open Catalog

def words : List String := ["הלכה:", "הַמּוֹצִיא", "זִבְלוֹ", "כול׳.", "תַּנֵּי.", "פּוֹרֵק", "אָדָם", "זִבְלוֹ", "בְפֶתַח", "חֲצֵירוֹ", "בִּרְשׁוּת", "הָרַבִּים", "לְפַנּוֹתוֹ", "מִיַּד.", "אֲבַל", "לַשְׁהוֹתוֹ", "אָסוּר.", "בָּא", "אֶחָד", "וְהוּזָּק", "הֲרֵי", "זֶה", "חַיָיב.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "בְּשָׁעַת", "הַזְּבָלִים", "פּוֹרֵק", "אָדָם", "זִבְלוֹ", "בְפֶתַח", "חֲצֵירוֹ", "בִּרְשׁוּת", "הָרַבִּים", "כְּדֵי", "שֶׁיִּתְפָּרֵךְ", "בְּרַגְלֵי", "אָדָם", "וּבְהֵמָה", "ל̇", "יוֹם.", "שֶׁעַל", "מְנָת", "כֵּן", "הִנְחִיל", "יְהוֹשֻׁעַ", "לְיִשְׂרָאֵל", "אֶת", "הָאָרֶץ.", "פּוֹרֵק", "אָדָם", "עַפְרוֹ", "בְפֶתַח", "חֲצֵירוֹ", "בִּרְשׁוּת", "הָרַבִּים", "לִשְׁרוֹתוֹ", "וּלְהַעֲלוֹתוֹ", "עַל", "גַּבֵּי", "דִּימוֹס", "מִיַּד.", "לַשְׁהוֹתוֹ", "אָסוּר.", "בָּא", "אַחֵר", "וְהוּזָּק", "בּוֹ", "חַיָיב.", "לֹא", "יְהֵא", "גוֹבֵל", "בְּצַד", "זֶה", "[וּבוֹנֶה", "בְצַד", "זֶה]", "אֶלָּא", "בְמָקוֹם", "שֶׁבּוֹנֵהוּ.", "פּוֹרֵק", "אָדָם", "אֲבָנָיו", "בְפֶתַח", "חֲצֵירוֹ", "בִּרְשׁוּת", "הָרַבִּים", "לְפַנּוֹתָן", "מִיַּד.", "לַשְׁהוֹתָן", "אָסוּר.", "בָּא", "אַחֵר", "וְהוּזָּק", "בָּהֶן", "חַיָיב.", "מָסָר", "הַחוֹצֵב", "לַגַּמָּל", "הַגַּמָּל", "חַיָיב.", "גַּמָּל", "לַסַּתָּת", "הַסַּתָּת", "חַיָיב.", "סַתָּת", "לַסַּבָּל", "הַסַּבָּל", "חַיָיב.", "הֶעֱלָה", "עַל", "גַּבֵּי", "בִימוֹס", "וְהָיָה", "מְפַקְפֵּק", "בָּהּ", "וְנָפְלָה", "הָאַרְדִּכַל", "חַיָיב.", "מְסָרָהּ", "(הַסַּתָּת", "לַסַּבָּל)", "[הַחַצָּב", "לַסַּתָּת]", "וְהוּזַּק", "בֵּין", "בְּסִיתּוּת", "בֵּין", "בָּאֶבֶן", "הַסַּתָּת", "חַיָיב.", "הַסַּתָּת", "לַסַּבָּל", "וְהוּזַּק", "בְּסִיתּוּת", "הַסַּתָּת", "חַיָיב.", "בָּאֶבֶן", "הַסַּבָּל", "חַיָיב.", "עָלְתָה", "וְיָשְׁבָה", "בְדִימוֹס", "וְנָפְלָה", "פָטוּר."]

abbrev mayLeaveManure (yehudaView manureSeason : Bool) (days : Nat) : Bool := yehudaView && manureSeason && days ≤ 30

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 3 = ["רִבִּי", "יוּדָה", "אוֹמֵר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 5 = ["לְפַנּוֹתוֹ", "מִיַּד.", "אֲבַל", "לַשְׁהוֹתוֹ", "אָסוּר."]) ∧
    (mayLeaveManure false true 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 5 = ["בְּשָׁעַת", "הַזְּבָלִים", "פּוֹרֵק", "אָדָם", "זִבְלוֹ"]) ∧
    (mayLeaveManure true true 30 = true ∧ mayLeaveManure true true 31 = false ∧ mayLeaveManure true false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManureInThePublicDomainThirtyDays
