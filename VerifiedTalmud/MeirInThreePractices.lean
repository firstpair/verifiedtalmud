import VerifiedTalmud.Catalog
/-! 7:10:2. Rabbi Zeira’s report from Rabbi Yoḥanan names two practices. The additional report about Esther adds exactly one subject to that list. Combining the reports covers each of the three listed matters. The inference is confined to reported practice in these cases. -/
namespace Talmud.MeirInThreePractices
open Catalog

def words : List String := ["הלכה:", "פיס׳.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "זֹאת", "אוֹמֶרֶת", "שֶׁאֵין", "הַמָּעוֹת", "קוֹנוֹת", "דְּבַר", "תּוֹרָה.", "מֵעַתָּה", "אֲפִילוּ", "בָא", "לֹו", "אֶצֶל", "הַחֶנְוָונִי.", "שַׁנְיָיא", "הִיא.", "שֶׁמָּא", "יִשְׁכַּח", "וְיוֹצִיאֶנָּהּ.", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "חִינְנָא.", "אַבָּא", "לֹא", "אָמַר", "כֵּן.", "אֶלָּא", "וַחֲכָמִים", "אוֹמְרִים", "לֹא", "זָכוּ", "לֹו", "מְעוֹתָיו.", "זֹאת", "אוֹמֶרֶת", "שֶׁהַמָּעוֹת", "קוֹנוֹת", "דְּבַר", "תּוֹרָה.", "מוֹדִין", "בִּשְׁאָר", "כָּל", "אָדָם", "שֶׁזִּכּוּ", "לֹו", "מְעוֹתָיו.", "שֶׁכֵּן", "חֶנְוָונִי", "מְזַכֶּה", "לָהֶן", "עַל", "יְדֵי", "אַחֵר.", "שֶׁאֵין", "מְעָרְבִין", "לָאָדָם", "אֶלָּא", "מִדַּעְתּוֹ.", "מַתְנִיתָא", "דְּרִבִּי", "מֵאִיר.", "דְּרִבִּי", "מֵאִיר", "אָמַר.", "עַל", "יְדֵי", "עֵירוּב", "וְעַל", "יְדֵי", "שִׁיתּוּף.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "בָּעֵירוּבִין", "וּבְתַעֲנִית", "צִיבּוּר", "נָהֲגוּ", "הַכֹּל", "כְּרִבִּי", "מֵאִיר.", "רִבִּי", "יַעֲקֹב", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "אַף", "בִּמְגִילַּת", "אֶסְתֵּר", "נָהֲגוּ", "הַכֹּל", "כְּרִבִּי", "מֵאִיר", "."]

inductive Matter where | eruv | fast | megillah deriving DecidableEq
def zeiraList (m : Matter) := decide (m ≠ .megillah)
def combined (m : Matter) := zeiraList m || decide (m = .megillah)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rav-zera» then decide ((words.drop 78).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-meir» then decide ((words.drop 100).take 2 = ["כְּרִבִּי", "מֵאִיר"]) else
  false

theorem textualCase (m : Matter) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 83).take 7 = ["בָּעֵירוּבִין", "וּבְתַעֲנִית", "צִיבּוּר", "נָהֲגוּ", "הַכֹּל", "כְּרִבִּי", "מֵאִיר."] ∧
     (words.drop 95).take 7 = ["אַף", "בִּמְגִילַּת", "אֶסְתֵּר", "נָהֲגוּ", "הַכֹּל", "כְּרִבִּי", "מֵאִיר"]) ∧
    (combined m ≠ zeiraList m ↔ m = .megillah) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Matter) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 83).take 7 = ["בָּעֵירוּבִין", "וּבְתַעֲנִית", "צִיבּוּר", "נָהֲגוּ", "הַכֹּל", "כְּרִבִּי", "מֵאִיר."] ∧
     (words.drop 95).take 7 = ["אַף", "בִּמְגִילַּת", "אֶסְתֵּר", "נָהֲגוּ", "הַכֹּל", "כְּרִבִּי", "מֵאִיר"]) ∧
    (combined m = true ∧ (zeiraList m = true ↔ m = .eruv ∨ m = .fast)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MeirInThreePractices
