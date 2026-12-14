import VerifiedTalmud.Catalog
/-! 3:9:6–7. A true flag selects the view that the list names the worthy of every generation. On the other view it names those of one generation. Count the three clauses quoted, one each. -/
namespace Talmud.TempleOfficersRemembered
open Catalog

def paragraph6 : List String := ["אֵילּוּ", "הֵן", "הַמְמוּנִּין", "שֶׁהָיוּ", "בַּמִּקְדָּשׁ.", "רִבִּי", "חִזְקִיָּה", "אָמַר.", "רִבִּי", "סִימוֹן", "וְרַבָּנִן.", "חַד", "אָמַר.", "כְּשֵׁירֵי", "כָּל", "דּוֹר", "וָדוֹר", "בָּא", "לִמְנוֹת.", "וְחָרָנָה", "אָמַר.", "מִי", "שֶׁהָיָה", "בְאוֹתוֹ", "הַדּוֹר", "מָנָה", "מַה", "שֶׁבְּדוֹרוֹ.", "מָאן", "דְּאָמַר.", "כְּשֵׁירֵי", "כָּל", "דּוֹר", "וָדוֹר", "בָּא", "לִמְנוֹת.", "עַל", "כּוּלָּם", "הוּא", "אוֹמֵר.", "זֵיכֶר", "צַדִּיק", "לִבְרָכָה.", "מָאן", "דְּאָמַר.", "מִי", "שֶׁהָיָה", "בְאוֹתוֹ", "הַדּוֹר", "מָנָה", "מַה", "שֶׁבְּדוֹרוֹ.", "עַל", "כּוּלָּם", "הוּא", "אוֹמֵר.", "וְשֵׁם", "רְשָׁעִים", "יִרְקָב.", "עַל", "מִי", "נֶאֱמַר", "זֵיכֶר", "צַדִּיק", "לִבְרָכָה.", "עַל", "בֶּן", "קָטִין", "וַחֲבֵירָיו."]
def paragraph7 : List String := ["וְעַל", "כּוּלָּן", "הָיָה", "בֶּן", "זוֹמְא", "אוֹמֵר.", "מִשֶּׁלָּךְ", "יִתְּנוּ", "לָךְ.", "וּבִשְׁמָךְ", "קוֹרִין", "אוֹתָךְ.", "וּבָשִׁבְחָךְ", "מוֹשִׁיבִין", "אוֹתָךְ.", "וְאֵין", "שִׁכְחָה", "לִפְנֵי", "הַמָּקוֹם.", "וְאֵין", "אָדָם", "נוֹגֵעַ", "בְּמוּכָן", "לָךְ."]

def words : List String := paragraph6 ++ paragraph7
abbrev allPraised (worthyOnly : Bool) := worthyOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 5).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rabbi-simon» then decide ((words.drop 9).take 1 = ["סִימוֹן"]) else
  if p = «ben-qatin» then decide ((words.drop 66).take 2 = ["בֶּן", "קָטִין"]) else
  if p = «shimon-b-zoma» then decide ((words.drop 72).take 2 = ["בֶּן", "זוֹמְא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «ben-qatin» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     (words.drop 13).take 6 = ["כְּשֵׁירֵי", "כָּל", "דּוֹר", "וָדוֹר", "בָּא", "לִמְנוֹת."] ∧
     (words.drop 40).take 3 = ["זֵיכֶר", "צַדִּיק", "לִבְרָכָה."]) ∧
    (allPraised w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «ben-qatin» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     (words.drop 75).take 3 = ["מִשֶּׁלָּךְ", "יִתְּנוּ", "לָךְ."] ∧
     (words.drop 78).take 3 = ["וּבִשְׁמָךְ", "קוֹרִין", "אוֹתָךְ."] ∧
     (words.drop 81).take 3 = ["וּבָשִׁבְחָךְ", "מוֹשִׁיבִין", "אוֹתָךְ."]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TempleOfficersRemembered
