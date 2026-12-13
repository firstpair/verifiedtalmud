import VerifiedTalmud.Catalog
/-! 5:1:12. The place in Rabbi Pinḥas’s offering analogy is the unique setting named both there and in the teaching about seeking God. The model records explicit mentions only. In the printed reading, the house of study is the sole addition to the first comparison. The supplied answer about nearness repeats the same pair of settings. -/
namespace Talmud.PinhasAndTheTwoPlacesOfPrayer
open Catalog

def words : List String := ["רִבִּי", "פִינְחָס", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָא", "הַמִּתְפַּלֵּל", "בְּבֵית", "הַכְּנֶסֶת", "כְּאִילּוּ", "מַקְרִיב", "מִנְחָה", "טְהוֹרָה.", "מַה", "טַעַם", "כַּאֲשֶׁר", "יָבִיאוּ", "בְּנֵי", "יִשְׂרָאֵל", "אֶת", "הַמִּנְחָה", "בִּכְלִי", "טָהוֹר", "בֵּית", "יי.", "רִבִּי", "[יִרְמְיָה]", "בְּשֵׁם", "רִבִּי", "אַבָּהוּ", "דִּרְשׁוּ", "אֶת", "יי", "בְּהִמָּ‍צְאוֹ.", "אֵיכַן", "הוּא", "מָצוּי.", "בְּבָתֵּי", "כְּנֵיסִיּוֹת", "וּבְבָתֵּי", "מִדְרָשׁוֹת.", "קְרָאוּהוּ", "בִּהְיוֹתוֹ", "קָרוֹב.", "אֵיכַן", "הוּא", "קָרוֹב.", "[בְּבָתֵּי", "כְּנֵסִיּוֹת", "וּבְבָתֵּי", "מִדְרָשׁוֹת.]", "אָמַר", "רִבִּי", "יִצְחָק", "בֵּי", "רִבִּי", "אֶלְעָזָר", "וְלֹא", "עוֹד", "אֶלָּא", "שֶּׁאֱלֹהֵיהֶן", "עוֹמֵד", "עַל", "גַּבָּן.", "מַאי", "טַעְמָא", "אֱלֹהִים", "נִצָּב", "בַּעֲדַת", "אֵל", "בְּקֶרֶב", "אֱלֹהִים", "יִשְפּוֹט."]

inductive Place where
 | synagogue | study | other
 deriving DecidableEq
def offered (x : Place) := x = .synagogue
def sought (x : Place) := x = .synagogue ∨ x = .study

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((words.drop 0).take 2 = ["רִבִּי", "פִינְחָס"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 3).take 2 = ["רִבִּי", "הוֹשַׁעְיָא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 27).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yitzhak-b-elazar» then decide ((words.drop 51).take 5 = ["רִבִּי", "יִצְחָק", "בֵּי", "רִבִּי", "אֶלְעָזָר"]) else
  false

theorem textualCase (x : Place) :
    (inPassage «rabbi-pinchas» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yitzhak-b-elazar» = true ∧
     (words.drop 5).take 7 = ["הַמִּתְפַּלֵּל", "בְּבֵית", "הַכְּנֶסֶת", "כְּאִילּוּ", "מַקְרִיב", "מִנְחָה", "טְהוֹרָה."] ∧
     (words.drop 36).take 4 = ["בְּבָתֵּי", "כְּנֵיסִיּוֹת", "וּבְבָתֵּי", "מִדְרָשׁוֹת."]) ∧
    ((offered x ∧ sought x) ↔ x = .synagogue) := by
  refine ⟨by decide, ?_⟩
  cases x <;> unfold offered sought <;> decide

theorem consequence (x : Place) :
    (inPassage «rabbi-pinchas» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yitzhak-b-elazar» = true ∧
     (words.drop 43).take 3 = ["אֵיכַן", "הוּא", "קָרוֹב."] ∧
     (words.drop 46).take 4 = ["[בְּבָתֵּי", "כְּנֵסִיּוֹת", "וּבְבָתֵּי", "מִדְרָשׁוֹת.]"] ∧
     (words.drop 65).take 4 = ["אֱלֹהִים", "נִצָּב", "בַּעֲדַת", "אֵל"]) ∧
    ((sought x ∧ ¬ offered x) ↔ x = .study) := by
  refine ⟨by decide, ?_⟩
  cases x <;> unfold offered sought <;> decide

end Talmud.PinhasAndTheTwoPlacesOfPrayer
