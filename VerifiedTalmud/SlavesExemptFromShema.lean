import VerifiedTalmud.Catalog
/-! 3:3:3–7. Excluded. Obligated. -/
namespace Talmud.SlavesExemptFromShema
open Catalog

def paragraph3 : List String := ["עֲבָדִים", "מְנַיִין", "שֶׁנֶּאֱמַר", "שְׁמַע", "יִשְׂרָאֵל", "יי", "אֱלֹהֵינוּ", "יי", "אֶחָד.", "אֶת", "שֶׁאֵין", "לוֹ", "אָדוֹן", "אֶלָּא", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "יָצָא", "הָעֶבֶד", "שֶׁיֵּשּׁ", "לוֹ", "אָדוֹן", "אַחֵר."]
def paragraph4 : List String := ["קְטַנִּים", "מְנַיִין", "לְמַעַן", "תִּהְיֶה", "תּוֹרַת", "יי", "בְּפִיךָ", "בְּשָׁעָה", "שֶׁהוּא", "תָדִיר", "בָּהּ."]
def paragraph5 : List String := ["וְחַיָיבִין", "בִתְפִילָּה", "כְּדֵי", "שֶׁיְּהֵא", "כָּל", "אֶחָד", "וְאֶחָד", "מְבַקֵּשׁ", "רַחֲמִים", "עַל", "עַצְמוֹ."]
def paragraph6 : List String := ["וּבַמְּזוּזָה", "דִּכְתִיב", "וּכְתַבְתָּם", "עַל", "מְזוּזוֹת", "בֵּיתֶךְ", "וּבִשְׁעָרֶיךָ."]
def paragraph7 : List String := ["וּבִרְכַּת", "הַמָּזוֹן", "דִּכְתִיב", "וְאָכַלְתָּ", "וְשָׂבָעְתָּ", "וּבֵרַכְתָּ", "אֶת", "יי", "אֱלֹהֶיךָ."]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev shema5037 : Bool := false

theorem textualCase  :
    ((words.drop 17).take 6 = ["יָצָא", "הָעֶבֶד", "שֶׁיֵּשּׁ", "לוֹ", "אָדוֹן", "אַחֵר."]) ∧
    (shema5037 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 2 = ["וְחַיָיבִין", "בִתְפִילָּה"]) ∧
    (shema5037 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlavesExemptFromShema
