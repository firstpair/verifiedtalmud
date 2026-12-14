import VerifiedTalmud.Catalog
/-! 1:8:4–6. Days counted from Sunday as 1: not Thursday (5) or Friday (6); the House of Shammai forbid even Wednesday (4), the House of Hillel permit it. Rebbi Yose the priest never had his letter found in a gentile’s hand. Not within three days before the Sabbath in a war of choice; in a war of obligation even on the Sabbath, as Jericho fell on a Sabbath. -/
namespace Talmud.LettersSeaVoyagesAndSiegesBeforeShabbat
open Catalog

def paragraph4 : List String := ["אֵין", "מְשַׁלְּחִין", "אִיגְרוֹת", "בְּיַד", "גּוֹי", "לֹא", "בְעֶרֶב", "שַׁבָּת", "וְלֹא", "בַחֲמִישִּׁי", "בַשַּׁבָּת.", "בֵּית", "שַׁמַּי", "אוֹסְרִין", "אֲפִילו", "בָרְבִיעִי.", "וּבֵית", "הִלֵּל", "מַתִּירִין.", "אָמְרוּ", "עָלָיו", "עַל", "רִבִּי", "יוֹסֵי", "הַכֹּהֵן", "שֶׁלֹּא", "נִמְצָא", "כְתָבוֹ", "בְיַד", "גּוֹי", "מֵעוֹלָם."]
def paragraph5 : List String := ["אֵין", "מַפְרִישִׂין", "לְיָם", "הַגָּדוֹל", "לֹא", "בְעֶרֶב", "שַׁבָּת", "וְלֹא", "בַחֲמִישִּׁי", "בַשַּׁבָּת.", "בֵּית", "שַׁמַּי", "אוֹסְרִין", "אֲפִילו", "בָרְבִיעִי.", "וּבֵית", "הִלֵּל", "מַתִּירִין.", "אִם", "הָיָה", "דָבָר", "שֶׁלַּסַּכָּנָה.", "כְּגוֹן", "מִצּוֹר", "לְצִידוֹן.", "מוּתָּר."]
def paragraph6 : List String := ["אֵין", "מְקִיפִין", "עַל", "עִיר", "שֶׁלְּגוֹיִם", "פָּחוּת", "מִשְּׁלֹשָׁה", "יָמִים", "קוֹדֶם", "לַשַּׂבָּת.", "הָדָא", "דְתֵימַר", "בְּמִלְחֶמֶת", "הָרָשׁוּת.", "אֲבָל", "בְּמִלְחֶמֶת", "חוֹבָה", "אֲפִילוּ", "בַשַּׁבָּת.", "שֶׁכֵּן", "מָצִינוּ", "שֶׁלֹּא", "נִכְבְּשָׁה", "יְרֵיחוֹ", "אֶלָּא", "בַשַּׁבָּת.", "דִּכְתִיב", "כֹּה", "תַעֲשֶׂה", "שֵׁשֶׁת", "יָמִים.", "וּכְתִיב", "וּבַיּוֹם", "הַשְּׁבִיעִי", "תָּסוֹבּוּ", "אֶת", "הָעִיר", "שֶׁבַע", "פְּעָמִים.", "וּכְתִיב", "עַד", "רִדְתָּהּ.", "אֲפִילוּ", "בַשַּׁבָּת."]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev maySend (day : Nat) (shammai : Bool) : Bool := decide (day ≤ 4) && !(shammai && day == 4)
abbrev siegeAllowed (daysBefore : Nat) (obligatory : Bool) : Bool := obligatory || decide (daysBefore ≥ 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hakohen» then decide ((words.drop 21).take 4 = ["עַל", "רִבִּי", "יוֹסֵי", "הַכֹּהֵן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hakohen» = true ∧
     (words.drop 5).take 11 = ["לֹא", "בְעֶרֶב", "שַׁבָּת", "וְלֹא", "בַחֲמִישִּׁי", "בַשַּׁבָּת.", "בֵּית", "שַׁמַּי", "אוֹסְרִין", "אֲפִילו", "בָרְבִיעִי."]) ∧
    (maySend 4 false = true ∧ maySend 4 true = false ∧ maySend 5 false = false ∧ maySend 6 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hakohen» = true ∧
     (words.drop 57).take 10 = ["אֵין", "מְקִיפִין", "עַל", "עִיר", "שֶׁלְּגוֹיִם", "פָּחוּת", "מִשְּׁלֹשָׁה", "יָמִים", "קוֹדֶם", "לַשַּׂבָּת."]) ∧
    (siegeAllowed 2 false = false ∧ siegeAllowed 3 false = true ∧ siegeAllowed 0 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LettersSeaVoyagesAndSiegesBeforeShabbat
