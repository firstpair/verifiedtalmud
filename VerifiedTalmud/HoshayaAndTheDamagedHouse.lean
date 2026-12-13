import VerifiedTalmud.Catalog
/-! 5:1:18. For a house breached on one or two sides, the reported roof qualification changes the outcome only for two breached sides. The model takes the building to have been residential. Within the cases specified, exclusion from the measurement determines both facts at once. The argument does not extend that classification to a courtyard never enclosed as a dwelling. -/
namespace Talmud.HoshayaAndTheDamagedHouse
open Catalog

def words : List String := ["תַּנֵּי", "בְשֵׁם", "רִבִּי", "יוּדָה.", "אַף", "זִיזֶיהָ", "וְכָתְלֶיהָ", "הָיוּ", "נִמְדָּדִין", "עִמָּהּ.", "בָּעֵי", "רַב", "הוֹשַׁעְיָה.", "אֲוֵיר", "חָצֵר", "מָהוּ", "שֶׁיִּמּוֹד", "עִמָּהּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "בַּיִת", "שֶׁנִּפְרָץ", "מֵרוּחַ", "אַחַת", "נִמְדָּדּ", "עִמָּהּ.", "מִשְׁתֵּי", "רוּחוֹת", "אֵין", "נִמְדָּדּ", "עִמָּהּ.", "רִבִּי", "אַבִּין", "בְשֵׁם", "רַב", "יְהוּדָה.", "בְּשֶׁנִּיטְלָה", "קוֹרָתוֹ.", "אֲבָל", "אִם", "לֹא", "נִיטְלָה", "קוֹרָתוֹ", "נִמְדָּדּ", "עִמָּהּ.", "אִם", "בְּשֶׁנִּיטְלָה", "קוֹרָתוֹ", "לֹא", "כַאֲוֵיר", "חָצֵר", "הוּא.", "תַּמָּן", "הוּקָּף", "לְבֵית", "דִּירָה.", "בְּרַם", "הָכָא", "לֹא", "הוּקָּף", "לְדִירָה.", "וּכְשֶׁהוֹא", "מוֹדֵד", "לֹא", "יְהֵא", "מוֹדֵד", "מִן", "הָאֶמְצָעִי", "מִפְּנֵי", "שֶׁהוּא", "מַפְסִיד.", "אֶלָּא", "מִן", "הַקְּרָנוֹת."]

def measured (two roof : Bool) := !two || roof

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 11).take 2 = ["רַב", "הוֹשַׁעְיָה."]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 35).take 2 = ["רַב", "יְהוּדָה."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רִבִּי", "יוּדָה."]) else
  false

theorem textualCase (two : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 6 = ["בַּיִת", "שֶׁנִּפְרָץ", "מֵרוּחַ", "אַחַת", "נִמְדָּדּ", "עִמָּהּ."] ∧
     (words.drop 27).take 5 = ["מִשְׁתֵּי", "רוּחוֹת", "אֵין", "נִמְדָּדּ", "עִמָּהּ."] ∧
     (words.drop 39).take 7 = ["אֲבָל", "אִם", "לֹא", "נִיטְלָה", "קוֹרָתוֹ", "נִמְדָּדּ", "עִמָּהּ."]) ∧
    (measured two true ≠ measured two false ↔ two = true) := by
  refine ⟨by decide, ?_⟩
  cases two <;> decide

theorem consequence (two roof : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 37).take 2 = ["בְּשֶׁנִּיטְלָה", "קוֹרָתוֹ."] ∧
     (words.drop 39).take 7 = ["אֲבָל", "אִם", "לֹא", "נִיטְלָה", "קוֹרָתוֹ", "נִמְדָּדּ", "עִמָּהּ."] ∧
     (words.drop 53).take 4 = ["תַּמָּן", "הוּקָּף", "לְבֵית", "דִּירָה."]) ∧
    (measured two roof = false ↔ two = true ∧ roof = false) := by
  refine ⟨by decide, ?_⟩
  cases two <;> cases roof <;> decide

end Talmud.HoshayaAndTheDamagedHouse
