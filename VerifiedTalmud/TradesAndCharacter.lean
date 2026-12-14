import VerifiedTalmud.Catalog
/-! 4:11:6–8. Count the seven trades named: donkey driver, camel driver, sailor, potter, wagoner, shepherd and shopkeeper. He contrasts a distinguished trade with a defective one. The sayings taught by Rabbi Shimon ben Yoḥai in the previous paragraph are not modeled. -/
namespace Talmud.TradesAndCharacter
open Catalog

def paragraph6 : List String := ["פִּיסְקָא.", "לֹא", "יְלַמֵּד", "אָדָם", "אֶת", "בְּנוֹ", "אוּמָּנוּת", "בֵּין", "הַנָּשִׁים", "כול׳.", "תַּנֵּי.", "לֹא", "יְלַמֵּד", "אָדָם", "אֶת", "בְּנוֹ", "חַמָּר", "וְגַמָּל", "וְסַפָּן", "קַדָּר", "קָרָר", "רוֹעֶה", "חֶנְוָונִי", "מִפְּנֵי", "שֶׁאוּמְנוּתָן", "אוּמָנוּת", "לִיסְטִין."]
def paragraph7 : List String := ["פִּיסְקָא.", "אַבָּא", "אוֹרְיַָין", "אִישׁ", "צַיידָן", "אוֹמֵר", "מִשּׁוּם", "אַבָּא", "שָָׁאוּל", "כול׳.", "רוֹב", "חַמָּרִים", "רְשָׁעִים.", "רוֹב", "גַּמָּלִין", "כְּשֵׁירִין.", "רוֹב", "סַפָּנִין", "חֲסִידִים.", "רוֹב", "מַמְזֵירִין", "פִּקְחִין.", "רוֹב", "עֲבָדִים", "נָאִים.", "רוֹב", "בְּנֵי", "אָבוֹת", "בּוֹיְישָׁנִים.", "רוֹב", "בָּנִים", "דוֹמִין", "לַאֲחֵי", "הָאֵם.", "כָּשֵׁר", "שֶׁבָּרוֹפְאִים", "לְגֵיהִנָּם.", "הַכָּשֵׁר", "שֶׁבַּטַּבָּחִין", "שׁוּתָף", "עֲמָלֵק.", "תַּנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "הַכָּשֵׁר", "שֶׁבַּגּוֹיִם", "הֲרוֹג.", "הַטּוֹב", "שֶׁבַּנְּחָשִׁים", "רְצַץ", "אֶת", "מוֹחוֹ.", "הַכְּשֵׁירָה", "שֶׁבַּנָּשִׁים", "בַּעֲלַת", "כְּשָׁפִים.", "אַשְׁרֵי", "מִי", "שֶׁעוֹשֶׂה", "רְצוֹן", "הַמָּקוֹם."]
def paragraph8 : List String := ["רִבִּי", "מֵאִיר", "אוֹמֵר.", "מִכָּל", "מָקוֹם", "אָדָם", "מִתְפַּרְנֵס.", "אַשְׁרֵי", "מִי", "שֶׁרוֹאֶה", "אֶת", "הוֹרָיו", "בְּאוּמָנוּת", "מְעוּלָּה.", "אוֹי", "לוֹ", "לְמִי", "שֶׁרוֹאֶה", "אֶת", "הוֹרָיו", "בְּאוּמָנוּת", "פְּגוּמָה."]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 70).take 3 = ["שִׁמְעוֹן", "בֶּן", "יוֹחַי."]) else
  if p = «rabbi-meir» then decide ((words.drop 91).take 1 = ["מֵאִיר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 7 = ["חַמָּר", "וְגַמָּל", "וְסַפָּן", "קַדָּר", "קָרָר", "רוֹעֶה", "חֶנְוָונִי"]) ∧
    (a = 3 → b = 2 → c = 2 → a + b + c = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 97).take 15 = ["אַשְׁרֵי", "מִי", "שֶׁרוֹאֶה", "אֶת", "הוֹרָיו", "בְּאוּמָנוּת", "מְעוּלָּה.", "אוֹי", "לוֹ", "לְמִי", "שֶׁרוֹאֶה", "אֶת", "הוֹרָיו", "בְּאוּמָנוּת", "פְּגוּמָה."]) ∧
    (g = 1 → b = 1 → g + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TradesAndCharacter
