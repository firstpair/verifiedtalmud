import VerifiedTalmud.Catalog
/-! 1:4:1. The first flag says one cleans them, the second that they were cleaned, the third that a heap was made. If one cleans them, from the cleaning; if not, from the heap. The first flag says the dish is boiling, the second that one follows Rabbi Yehuda, the third that the food contains vinegar or brine. The first tanna forbids a boiling pot; Rabbi Yehuda allows everything but vinegar and brine. -/
namespace Talmud.MelonsCleanedOrHeapedAndOilInTheDish
open Catalog

def words : List String := ["משנה:", "וְאֵי", "זֶהוּ", "גוֹרְנָן", "לְמַעְשְׂרוֹת", "הַקִּישּׁוּאִין", "וְהַדִּילּוּעִין", "מִשֶּׁיְּפַקֵּיסוּ", "וְאִם", "אֵינוֹ", "מְפַקֵּס", "מִשֶּׁיַעֲמִיד", "עֲרֵימָה.", "אֲבַטִּיחַ", "מִשֶּׁיִּשָּׁלֵק.", "וְאִם", "אֵינוֹ", "מְשַׁלֵּק", "מִשֶׁיַּעֲשֶׂה", "מוּקְצֶה.", "יָרָק", "הַנֶּאֱגַד", "מִשֶּׁיּוּגָד.", "וְאִם", "אֵינוֹ", "אוֹגֵד", "מִשֶּׁיְּמַלֵּא", "אֶת", "הַכֶּלִי", "וְאִם", "אֵינוֹ", "מְמַלֵּא", "אֶת", "הַכֶּלִי", "מִשֶּׁיִּלְקוֹט", "כָּל", "צוֹרְכוֹ.", "כַּלְכָּלָה", "מִשֶּׁיְחַפֶּה", "וְאִם", "אֵינוֹ", "מְחַפֶּה", "מִשֶּׁיְמַלֵּא", "אֶת", "הַכֶּלִי", "וְאִם", "אֵינוֹ", "מְמַלֵּא", "אֶת", "הַכֶּלִי", "מִשֶּׁיִּלְקוֹט", "כָּל", "צוֹרְכוֹ.", "בְּמַה", "דְבָרִים", "אֲמוּרִים", "בְּמוֹלִיךְ", "לַשּׁוּק.", "אֲבָל", "בְּמוֹלִיךְ", "לְבֵיתוֹ", "אוֹכֵל", "מֵהֶן", "עֲרַאי", "עַד", "שֶׁהוּא", "מַגִּיעַ", "לְבֵיתוֹ.", "הַפֶּרֶד", "וְהַצִּימּוּקִין", "וְהֶחָרוּבִין", "מִשֶּׁיַּעֲמִיד", "עֲרֵימָה.", "הַבְּצָלִים", "מִשֶּׁיְּפַקֵּילוּ.", "וְאִם", "אֵינוֹ", "מְפַקֵּל", "מִשֶּׁיַּעֲמִיד", "עֲרֵימָה.", "הַתְּבוּאָה", "מִשֶּׁיְמָרֵחַ", "וְאִם", "אֵינוֹ", "מְמָרֵיחַ", "מִשֶּׁיַּעֲמִיד", "עֲרֵימָה.", "הַקִּטְנִיּוֹת", "מִשֶּׁיִּכְבּוֹר", "וְאִם", "אֵינוֹ", "כוֹבֵר", "עַד", "שֶּׁיְמָרֵחַ.", "אַף", "עַל", "פִּי", "שֶׁמֵּירֵחַ", "נוֹטֵל", "מִן", "הַקּוּטָּעִים", "וּמִן", "הַצְּדָדִים", "וּמִמַּה", "שֶׁבְּתוֹךְ", "הַתֶּבֶן", "וְאוֹכֵל.", "הַיַיִן", "מִשֶּׁיְּקַפֶּה", "אַף", "עַל", "פִּי", "שֶׁקִּיפָּה", "קוֹלֵט", "מִן", "הַגַּת", "הָעֶלְיוֹנָה", "וּמִן", "הַצִּינּוֹר", "וְשׁוֹתֶה.", "הַשֶׁמֶן", "מִשֶּׁיֵּרֵד", "לָעוּקָה", "אַף", "עַל", "פִּי", "שֶׁיָּרַד", "נוֹטֵל", "מִן", "הֶעֵקֶל", "וּמִן", "הַמַּמָּל", "וּמִבֵּין", "הַפַּצִּים", "וְנוֹתֵן", "לַחֲמִיטָה", "וּלְתוֹךְ", "הַתַּמְחוּי", "אֲבָל", "לֹא", "יִתֵּן", "לְלָפַּס", "וְלִקְדֵירָה", "כְּשֶׁהֵן", "מְרוּתָחִין.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "לַכֹּל", "הוּא", "נוֹתֵן", "חוּץ", "מִדָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "חוֹמֶץ", "וְצִיר."]

abbrev gorenReached (customarilyCleaned cleaned heaped : Bool) : Bool := if customarilyCleaned then cleaned else heaped
abbrev mayAddUntithedOil (boilingPot yehudaView vinegarOrBrine : Bool) : Bool := !boilingPot || (yehudaView && !vinegarOrBrine)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 145).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 8 = ["הַקִּישּׁוּאִין", "וְהַדִּילּוּעִין", "מִשֶּׁיְּפַקֵּיסוּ", "וְאִם", "אֵינוֹ", "מְפַקֵּס", "מִשֶּׁיַעֲמִיד", "עֲרֵימָה."]) ∧
    (gorenReached a b c = true ↔ ((a = true ∧ b = true) ∨ (a = false ∧ c = true))) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 145).take 12 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "לַכֹּל", "הוּא", "נוֹתֵן", "חוּץ", "מִדָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "חוֹמֶץ", "וְצִיר."]) ∧
    (mayAddUntithedOil a b c = false ↔ (a = true ∧ (b = false ∨ c = true))) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.MelonsCleanedOrHeapedAndOilInTheDish
