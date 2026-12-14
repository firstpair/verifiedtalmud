import VerifiedTalmud.Catalog
/-! 7:6:3–4. A true flag marks Reish Lakish, for whom the prevented act counts as done. The flag marks her cutting the hand herself. The case of the dried river came before Rav Naḥman bar Yaakov. -/
namespace Talmud.DuressAndFulfilment
open Catalog

def paragraph3 : List String := ["אָמַר", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבּי", "יוֹחָנָן.", "סֶדֶר", "סִימְפוֹן", "כָּךְ", "הוּא.", "אֲנָא", "פְּלָן", "בַּר", "פְּלָן", "מְקַדֵּשׁ", "לִיךְ", "אַנְתְּ", "פְּלָנִית", "בַּת", "פְּלָן", "עַל", "מְנָת", "לִיתֵּן", "לָךְ", "מִיקְמַת", "פְּלָן", "ומנכסים", "לְיוֹם", "פְּלָן.", "דְּאִין", "אָתָא", "יוֹם", "פְּלָן", "וְלָא", "כְּנַסְתִּיךְ", "לָא", "יְהַוֵּי", "לִי", "עָלַיִךְ", "כְּלוּם.", "אִירַע", "לוֹ", "אוֹנֶס.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "אוֹנְסָא", "כְּמָאן", "דְּלָא", "עֲבַד.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "אוֹנְסָא", "כְּמָאן", "דַּעֲבָד.", "עַל", "דַּעְתֵּיהּ", "דְּרֵישׁ", "לָקִישׁ", "אִין", "הֲוָה", "צְרִיךְ", "לְמֵיעֲבַד.", "וְאִין", "אֲתָא", "יוֹם", "פְּלָן", "וְלָא", "כְנָסָתָהּ", "לִי", "לֹא", "יְהַוֵּי", "לִי", "עָלַיִךְ", "כְּלוּם.", "רִבִּי", "יוֹחָנָן", "מִי", "דְמִיךְ", "פְּקִיד", "לִבְנָתֵיהּ", "דִּי", "יְהַוְויָין", "עָבְדָן", "כְּרֵישׁ", "לָקִישׁ.", "אָמַר.", "שֶׁמָּא", "יַעֲמֹד", "בֵּית", "דִּין", "אַחֵר", "וְיִסְבֹּר", "דִּכְוָותֵיהּ.", "וְנִמְצְאוּ", "בָנָיו", "בָּאִין", "לִידֵּי", "מַמְזֵירוּת."]
def paragraph4 : List String := ["חַד", "בַר", "נַשׁ", "אַקְדַּם", "פְּרִיטִין", "לְאִילְפָא", "וּנְגַב", "נַהֲרָא.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רַב", "נַחְמָן", "בַּר", "יַעֲקֹב.", "הָא", "אִילְפָא.", "אֵיְיתֵי", "נַהֲרָא.", "אַבָּא", "בַּר", "הוּנָא", "בְשֵׁם", "רִבִּי", "אַבָּא", "הֲוָה", "מַצְלֵי", "דִייגַב", "נַהֲרָא", "בְּגִין", "דְּנִיסַּב", "פְּרִיטוֹי.", "אָמַר.", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "בָּא", "סָבְרִין", "כְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "חָתְכָה", "כְּמִי", "שֶׁעִיכְּבָה.", "נֶחְתַּךְ", "יָדָהּ", "כְּמִי", "שֶׁלֹּא", "עִיכְּבָה."]

def words : List String := paragraph3 ++ paragraph4
abbrev countsAsDone (reishLakish : Bool) := reishLakish
abbrev sheHindered (sheCut : Bool) := sheCut

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 50).take 2 = ["רֵישׁ", "לָקִישׁ"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 112).take 3 = ["נַחְמָן", "בַּר", "יַעֲקֹב."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 46).take 4 = ["אוֹנְסָא", "כְּמָאן", "דְּלָא", "עֲבַד."] ∧
     (words.drop 53).take 3 = ["אוֹנְסָא", "כְּמָאן", "דַּעֲבָד."]) ∧
    (countsAsDone a ≠ countsAsDone b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 142).take 8 = ["חָתְכָה", "כְּמִי", "שֶׁעִיכְּבָה.", "נֶחְתַּךְ", "יָדָהּ", "כְּמִי", "שֶׁלֹּא", "עִיכְּבָה."]) ∧
    (sheHindered c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DuressAndFulfilment
