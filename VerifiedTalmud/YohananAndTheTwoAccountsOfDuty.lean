import VerifiedTalmud.Catalog
/-! 8:10:5. In Rabbi Yoḥanan’s discussion, a mandatory duty reaches even a person otherwise exempt. Under that rule, two classifications change an individual decision exactly when mandatory status differs and the person would otherwise be exempt. The passage turns to Asa’s proclamation. In the exemption model, the absence of a single exception among both kinds of people identifies mandatory status. Observing only the ordinarily obligated cannot do so. -/
namespace Talmud.YohananAndTheTwoAccountsOfDuty
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "מַשְׁמָעוּת", "בֵּינֵיהֶן.", "רִבִּי", "יְהוּדָה", "הָיָה", "קוֹרֵא", "לְמִלְחֶמֶת", "הָרְשׁוּת", "מִלְחֶמֶת", "מִצְוָה.", "אֲבָל", "בְּמִלְחֶמֶת", "חוֹבָה", "הַכֹּל", "יוֹצֵא", "אֲפִילוּ", "חָתָן", "מֵחֶדְרוֹ", "וְכַלָּה", "מֵחוּפָּתָהּ.", "אָמַר", "רַב", "חִסְדָּא.", "מַחֲלוֹקֶת", "בֵּינֵיהוֹן.", "רַבָּנִין", "אָמְרִין.", "מִלְחֶמֶת", "מִצְוָה", "זוֹ", "מִלְחֶמֶת", "דָּוִד.", "מִלְחֶמֶת", "חוֹבָה", "זוֹ", "מִלְחֶמֶת", "יְהוֹשֻׁעַ.", "רִבִּי", "יְהוּדָה", "הָיָה", "קוֹרֵא", "מִלְחֶמֶת", "[מִצְוָה]", "כְּגוֹן", "אֲנָן", "דְּאָזְלִין", "עֲלֵיהוֹן.", "מִלְחֶמֶת", "חוֹבָה", "כְּגוֹן", "דְּאַתְיָין", "אִינּוּן", "עֲלֵינָן.", "כְּתִיב", "וְהַמֶּלֶךְ", "אָסָא", "הִשְׁמִיעַ", "אֶת", "כָּל", "יְהוּדָה", "אֵין", "נָקִי.", "מָהוּ", "אֵין", "נָקִי.", "רִבִּי", "סִימוֹן", "וְרַבָּנִין.", "רִבִּי", "סִימוֹן", "אָמַר.", "אֵין", "נָקִי", "לְבֵיתוֹ", "שָׁעָה", "אַחַת.", "וְרַבָּנִין", "אָמְרִין.", "לֵית", "רְבִי", "בֵּרִיבִּי."]

def goes (mandatory ordinarilyExempt : Bool) := mandatory || !ordinarilyExempt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  if p = «king-david» then decide ((words.drop 34).take 1 = ["דָּוִד."]) else
  if p = «joshua» then decide ((words.drop 39).take 1 = ["יְהוֹשֻׁעַ."]) else
  if p = «asa» then decide ((words.drop 58).take 1 = ["אָסָא"]) else
  if p = «rabbi-simon» then decide ((words.drop 68).take 2 = ["רִבִּי", "סִימוֹן"]) else
  false

theorem textualCase (a b x : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «king-david» = true ∧
     inPassage «joshua» = true ∧
     inPassage «asa» = true ∧
     inPassage «rabbi-simon» = true ∧
     (words.drop 3).take 2 = ["מַשְׁמָעוּת", "בֵּינֵיהֶן."] ∧
     (words.drop 13).take 5 = ["אֲבָל", "בְּמִלְחֶמֶת", "חוֹבָה", "הַכֹּל", "יוֹצֵא"] ∧
     (words.drop 18).take 5 = ["אֲפִילוּ", "חָתָן", "מֵחֶדְרוֹ", "וְכַלָּה", "מֵחוּפָּתָהּ."]) ∧
    (goes a x ≠ goes b x ↔ a ≠ b ∧ x = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases x <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «king-david» = true ∧
     inPassage «joshua» = true ∧
     inPassage «asa» = true ∧
     inPassage «rabbi-simon» = true ∧
     (words.drop 63).take 2 = ["אֵין", "נָקִי."] ∧
     (words.drop 65).take 3 = ["מָהוּ", "אֵין", "נָקִי."] ∧
     (words.drop 74).take 5 = ["אֵין", "נָקִי", "לְבֵיתוֹ", "שָׁעָה", "אַחַת."]) ∧
    (((∀ x, goes m x = true) ↔ m = true) ∧ goes m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.YohananAndTheTwoAccountsOfDuty
