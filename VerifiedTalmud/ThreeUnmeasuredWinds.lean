import VerifiedTalmud.Catalog
/-! 9:2:9–10. Count the mountains and the hills. Count the days of Jonah, Elijah and Job once each. -/
namespace Talmud.ThreeUnmeasuredWinds
open Catalog

def paragraph9 : List String := ["אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "חֲנַנְיָה", "בְּשָׁעָה", "שֶׁהָרוּחַ", "יוֹצֵא", "לָעוֹלָם", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "מְשַׁבְּרוֹ", "בֶּהָרִים", "וּמְרַשְּׁלוֹ", "בִּגְבָעוֹת", "וְאוֹמֵר", "לוֹ", "תֵּן", "דַּעְתָּךְ", "שֶׁלֹּא", "תַזִּיק", "בִּרְיוֹתָי.", "מַה", "טַעַם", "כִּי", "רוּחַ", "מִלְּפָנַי", "יַעֲטוֹף.", "מְשַׁלְהִי", "לֵיהּ.", "כְּמַה", "דְּאַתְּ", "אֲמַר", "בְּהִתְעַטֵּף", "עָלַי", "רוּחִי.", "כָּל", "כַּךְ", "לָמָּה.", "רִבִּי", "חוּנָא", "בְשֵׁם", "רִבִּי", "אָחָא", "וּנְשָׁמוֹת", "אֲנִי", "עָשִׂיתִי.", "בִּשְׁבִיל", "נְשָׁמוֹת", "שֶׁעָשִׂיתִי."]
def paragraph10 : List String := ["אָמַר", "רִבִּי", "הוּנָא", "בִּשְׁלֹשָׁה", "מְקוֹמוֹת", "יָצָא", "הָרוּחַ", "שֶׁלֹּא", "בְּמִשְׁקָל", "וּבִיקֵּשׁ", "לְהַחֲרִיב", "אֶת", "הָעוֹלָם", "כּוּלּוֹ.", "אַחַת", "בִּימֵי", "יוֹנָה.", "וְאַחַת", "בִּימֵי", "אֱלִיָּהוּ.", "וְאַחַת", "בִּימֵי", "אִיּוֹב.", "בִּימֵי", "יוֹנָה", "וַיי", "הִטִּיל", "רוּחַ", "גְּדוֹלָה.", "בִּימֵי", "אִיּוֹב", "וְהִנֵּה", "רוּחַ", "גְּדוֹלָה", "בָּאָה", "מֵעֶבֶר", "הַמִּדְבָּר", "וגו׳.", "בִּימֵי", "אֱלִיָּהוּ", "מְנַיִין", "וְהִנֵּה", "יי", "עוֹבֵר", "וְרוּחַ", "גְּדוֹלָה", "חָזָק", "מְפָרֵק", "הָרִים.", "אָמַר", "רִבִּי", "יוּדָן", "בַּר", "שָׁלוֹם", "נֵימָר", "אוֹתוֹ", "שֶׁל", "אִיּוֹב", "בִּשְׁבִילוֹ", "הָיָה.", "וְשֶׁל", "יוֹנָה", "בִּשְׁבִילוֹ", "הָיָה.", "אֵין", "לָךְ", "אֶלָּא", "שֶׁל", "אֱלִיָּהוּ", "שֶׁהָיָה", "קוֹסְמִיקוֹן.", "וְהִנֵּה", "יי", "עוֹבֵר", "וכו׳.", "וְאַחַר", "כַּךְ", "רַעַשׁ", "וְאַחַר", "הָרַעַשׁ", "אֵשׁ", "לֹא", "בָּאֵשׁ", "יי."]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "חֲנַנְיָה"]) else
  if p = «rebbi-huna» then decide ((words.drop 53).take 1 = ["הוּנָא"]) else
  if p = «jonah» then decide ((words.drop 67).take 1 = ["יוֹנָה."]) else
  if p = «elijah» then decide ((words.drop 70).take 1 = ["אֱלִיָּהוּ."]) else
  if p = «job-of-uz» then decide ((words.drop 73).take 1 = ["אִיּוֹב."]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rebbi-huna» = true ∧
     inPassage «jonah» = true ∧
     inPassage «elijah» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 12).take 4 = ["מְשַׁבְּרוֹ", "בֶּהָרִים", "וּמְרַשְּׁלוֹ", "בִּגְבָעוֹת"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rebbi-huna» = true ∧
     inPassage «jonah» = true ∧
     inPassage «elijah» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 54).take 6 = ["בִּשְׁלֹשָׁה", "מְקוֹמוֹת", "יָצָא", "הָרוּחַ", "שֶׁלֹּא", "בְּמִשְׁקָל"] ∧
     (words.drop 65).take 3 = ["אַחַת", "בִּימֵי", "יוֹנָה."] ∧
     (words.drop 68).take 3 = ["וְאַחַת", "בִּימֵי", "אֱלִיָּהוּ."] ∧
     (words.drop 71).take 3 = ["וְאַחַת", "בִּימֵי", "אִיּוֹב."]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeUnmeasuredWinds
