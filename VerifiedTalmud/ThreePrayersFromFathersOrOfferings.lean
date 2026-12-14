import VerifiedTalmud.Catalog
/-! 4:1:7–9. Number the prayers 1 for morning, 2 for the afternoon and 3 for evening. Rabbi Shmuel bar Naḥmani’s view, that they follow the three changes of the day, is quoted in the preceding paragraph and is not modeled. Offering 1 is the morning daily offering and 2 the afternoon one. The evening prayer has none; Rabbi Tanḥuma then links it to the limbs consumed on the altar at night, which is not counted as an offering here. -/
namespace Talmud.ThreePrayersFromFathersOrOfferings
open Catalog

def paragraph7 : List String := ["מֵאֵיכַן", "לָמְדוּ", "שָׁלֹשׁ", "תְּפִילּוֹת.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָנִי", "אָמַר", "כְּנֶגֶד", "שָׁלֹשׁ", "פְּעָמִים", "שֶׁהַיּוֹם", "מִשְׁתַּנֶּה", "עַל", "הַבְּרִיּוֹת.", "בְּשַׁחַר", "צָרִיךְ", "אָדָם", "לוֹמַר", "מוֹדֶה", "אֲנִי", "לְפָנֶיךָ", "יי", "אֱלֹהַי", "וֶאֱלֹהֵי", "אֲבוֹתַי", "שֶׁהוֹצֵאתָנִי", "מֵאֲפֵילָה", "לְאוֹרָה.", "בְּמִנְחָה", "צָרִיךְ", "אָדָם", "לוֹמַר", "מוֹדֶה", "אֲנִי", "לְפָנֶיךָ", "יי", "אֱלֹהַי", "וֶאֱלֹהֵי", "אֲבוֹתַי", "כְּשֵׁם", "שֶׁזְּכִיתָנִי", "לִרְאוֹת", "הַחַמָּה", "בְמִזְרָח", "כַּךְ", "זָכִיתִי", "לִרְאוֹת", "בְּמַעֲרָב.", "בָּעֶרֶב", "צָרִיךְ", "לוֹמַר", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "יי", "אֱלֹהַי", "וֶאֱלֹהֵי", "אֲבוֹתַי", "כְּשֵׁם", "שֶׁהָיִיתִי", "בָּאֲפֵילָה", "וְהוֹצֵאתָנִי", "לְאוֹרָה", "כַּךְ", "תּוֹצִיאֵנִי", "מֵאֲפֵילָה", "לְאוֹרָה."]
def paragraph8 : List String := ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר", "תְּפִילּוֹת", "מֵאָבוֹת", "לִמְּדוּם.", "תְּפִילַּת", "הַשַּׁחַר", "מֵאַבְרָהָם", "אָבִינוּ", "וַיַּשְׁכֵּם", "אַבְרָהָם", "בַּבּוֹקֶר", "אֶל", "הַמָּקוֹם", "אֲשֶׁר", "עָמַד", "שָׁם", "לִפְנֵי", "יי.", "וְאֵין", "עֲמִידָה", "אֶלָּא", "תְפִילָּה", "כְּמָה", "דְתֵימַר", "וַיַּעֲמוֹד", "פִּינְחָס", "וַיְפַלֵּל.", "תְּפִילַּת", "הַמִּנְחָה", "מִיִּצְחָק", "אָבִינוּ.", "וַיֵּצֵא", "יִצְחָק", "לָשׂוּחַ", "בַּשָּׂדֶה", "וְאֵין", "שִׂיחָה", "אֶלָּא", "תְפִילָּה.", "כְּמָה", "דְתֵימַר", "תְּפִילָּה", "לֶעָנִי", "כִי", "יַעֲטוֹף", "וְלִפְנֵי", "יי", "יִשְׁפּוֹךְ", "שִׂיחוֹ.", "תְּפִילַּת", "הָעֶרֶב", "מִיַּעֲקֹב", "אָבִינוּ", "וַיִּפְגַּע", "בַּמָּקוֹם", "וַיָּלֶן", "שָׁם.", "וְאֵין", "פְּגִיעָה", "אֶלָּא", "תְפִילָּה", "כְּמָה", "דְתֵימַר", "יִפְגְּעוּ", "נָא", "בַּיי", "צְבָאוֹת.", "וְאוֹמֵר", "אַל", "תִּשָּׂא", "בַּעֲדָם", "רִינָּה", "וּתְפִילָּה", "וְאַל", "תִּפְגַּע", "בִּי."]
def paragraph9 : List String := ["וְרַבָּנָן", "אָמְרוּ", "תְּפִילּוֹת", "מִתְּמִידִין", "גָּמְרוּ.", "תְּפִילַּת", "הַשַּׁחַר", "מִתָּמִיד", "שֶׁל", "שַׁחַר.", "אֶת", "הַכֶּבֶשׂ", "אֶחָד", "תַּעֲשֶׂה", "בַבֹּקֶר.", "תְּפִילַּת", "הַמִּנְחָה", "מִתָּמִיד", "שֶׁל", "בֵּין", "הָעַרְבַּיִם.", "וְאֵת", "הַכֶּבֶשׂ", "הַשֵּׁנִי", "תַּעֲשֶׂה", "בֵּין", "הָעַרְבָּיִם.", "תְּפִילַּת", "הָעֶרֶב", "לֹא", "מָצְאוּ", "בַּמֶּה", "לִתְלוֹתָהּ", "וְשָׁנוּ", "אוֹתָהּ", "סְתָם.", "הֲדָא", "הִיא", "דְּתַנִּינָן", "תְּפִילַּת", "הָעֶרֶב", "אֵין", "לָהּ", "קֶבַע", "וְשֶׁל", "מוּסָפִין", "כָּל", "הַיּוֹם.", "אָמַר", "רִבִּי", "תַּנְחוּמָא", "עוֹד", "הִיא", "קָבְעוּ", "אוֹתָהּ", "כְּנֶגֶד", "אִיכּוּל", "אֵיבָרִים", "וּפְדָרִים", "שֶׁהָיוּ", "מִתְאַכְּלִין", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ", "כָּל", "הַלַּיְלָה."]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev prayerOf (p : Person) : Nat := if p = «abraham» then 1 else if p = «isaac» then 2 else if p = «jacob» then 3 else 0
abbrev offeringFor (prayer : Nat) : Option Nat := if prayer = 1 then some 1 else if prayer = 2 then some 2 else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 5).take 3 = ["שְׁמוּאֵל", "בַּר", "נַחְמָנִי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 70).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «abraham» then decide ((words.drop 79).take 1 = ["מֵאַבְרָהָם"]) else
  if p = «isaac» then decide ((words.drop 102).take 1 = ["מִיִּצְחָק"]) else
  if p = «jacob» then decide ((words.drop 124).take 1 = ["מִיַּעֲקֹב"]) else
  if p = «rabbi-tanhuma-b-abba» then decide ((words.drop 199).take 1 = ["תַּנְחוּמָא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «rabbi-tanhuma-b-abba» = true ∧
     (words.drop 74).take 3 = ["תְּפִילּוֹת", "מֵאָבוֹת", "לִמְּדוּם."]) ∧
    (prayerOf «abraham» = 1 ∧ prayerOf «isaac» = 2 ∧ prayerOf «jacob» = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «rabbi-tanhuma-b-abba» = true ∧
     (words.drop 151).take 3 = ["תְּפִילּוֹת", "מִתְּמִידִין", "גָּמְרוּ."] ∧
     (words.drop 176).take 9 = ["תְּפִילַּת", "הָעֶרֶב", "לֹא", "מָצְאוּ", "בַּמֶּה", "לִתְלוֹתָהּ", "וְשָׁנוּ", "אוֹתָהּ", "סְתָם."]) ∧
    (offeringFor 1 = some 1 ∧ offeringFor 2 = some 2 ∧ offeringFor 3 = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreePrayersFromFathersOrOfferings
