import VerifiedTalmud.Catalog
/-! 4:2:5–7. Count one formula for each named sage. Rabbi Tanḥum bar Iskolastika has no catalog entry and is counted without being modeled. The flags record the wish to do the divine will and the hindrance called the leaven in the dough. -/
namespace Talmud.ThreePrivatePrayers
open Catalog

def paragraph5 : List String := ["רִבִּי", "חִיָיא", "בַּר", "וָוא", "מַצְלִי", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "יי", "אֱלֹהֵינוּ", "וֵאלֹהֵי", "אֲבֹתֵינוּ", "שֶׁתִּתֵּן", "בְּלִבֵּינוּ", "לַעֲשׂוֹת", "תְּשׁוּבָה", "שְׁלֵימָה", "לְפָנֶיךְ", "שֶׁלֹּא", "נֵבוֹשׁ", "מֵאֲבוֹתֵינוּ", "לְעוֹלָם", "הַבָּא.", "רִבִּי", "יוּדָן", "בֵּי", "רִבִּי", "יִשְׁמָעְאֵל", "קָבַע", "לָהּ", "לַאֲמוֹרֵיהּ", "דְּיֵימָר", "בָּתָר", "פְּרִשָׁתֵיהּ", "כֵּן."]
def paragraph6 : List String := ["רִבִּי", "תַּנְחוּם", "בַּר", "אֵיסְכוֹלַסְטִיקָא", "מַצְלִי", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "יי", "אֱלֹהַי", "וֵאלֹהֵי", "אֲבוֹתַי", "שֶׁתִּשְׁבּוֹר", "וְתַשְׁבִּית", "עוּלּוֹ", "שֶׁל", "יֵצֶר", "הָרָע", "מִלִּבֵּינוּ", "שֶׁכַּךְ", "בְּרָאתָנוּ", "לַעֲשׂוֹת", "רְצוֹנָךְ", "וְאָנוּ", "חַיָיבִים", "לַעֲשׂוֹת", "רְצוֹנָךְ", "אַתְּ", "חָפֵץ", "וְאָנוּ", "חֲפֵיצִים", "וּמִי", "מְעַכֵּב", "שְׂאוֹר", "שֶׁבְּעִיסָּה", "גָּלוּי", "וְיָדוּעַ", "לְפָנֶיךְ", "שֶׁאֵין", "בָּנוּ", "כֹחַ", "לַעֲמוֹד", "בּוֹ.", "אֶלָּא", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "יי", "אֱלֹהַי", "וֵאלֹהֵי", "אֲבוֹתַי", "שֶׁתַּשְבִיתֵהוּ", "מֵעָלֵינוּ", "וְתַכְנִיעֵהוּ", "וְנַעֲשֵׂה", "רְצוֹנָךְ", "כִּרְצוֹנֵינוּ", "בְּלֵבָב", "שָׁלֵם."]
def paragraph7 : List String := ["רִבִּי", "יוֹחָנָן", "הֲוָה", "מַצְלִי", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "יי", "אֱלֹהַי", "וֵאלֹהֵי", "אֲבוֹתַי", "שֶׁתַּשְׁכֵּן", "בְּפוּרְיֵינוּ", "אַהֲבָה", "וְאַחֲוָה", "שָׁלוֹם", "וְרֵעוּת", "וְתַצְלִיחַ", "סוֹפֵינוּ", "אַחֲרִית", "וְתִקְוָה", "וְתַרְבֵּה", "גְּבוּלֵינוּ", "בְּתַלְמִידִים", "וְנָשִׂישׂ", "בְּחֶלְקֵינוּ", "בְגַן", "עֵדֶן", "וְתַקְּנֵינוּ", "לֵב", "טוֹב", "וְחָבֵר", "טוֹב", "וְנַשְׁכִּים", "וְנִמְצָא", "יִיחוּל", "לְבָבֵינוּ", "וְתָבוֹא", "לְפָנֶיךְ", "קוֹרַת", "נַפְשֵׁינוּ", "לְטוֹבָה."]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev doesWill (wants hindered : Bool) := wants && !hindered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 3 = ["חִיָיא", "בַּר", "וָוא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 95).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["רִבִּי", "חִיָיא", "בַּר", "וָוא", "מַצְלִי"] ∧
     (words.drop 35).take 5 = ["רִבִּי", "תַּנְחוּם", "בַּר", "אֵיסְכוֹלַסְטִיקָא", "מַצְלִי"] ∧
     (words.drop 94).take 4 = ["רִבִּי", "יוֹחָנָן", "הֲוָה", "מַצְלִי"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 64).take 6 = ["וְאָנוּ", "חֲפֵיצִים", "וּמִי", "מְעַכֵּב", "שְׂאוֹר", "שֶׁבְּעִיסָּה"]) ∧
    (doesWill true h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ThreePrivatePrayers
