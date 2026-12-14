import VerifiedTalmud.Catalog
/-! 5:1:9–10. The flags stand for liability as one who plucks and as one who reaps. The question asks which one applies. The flags record knowledge of the liability and knowledge of the manner of execution. Rabbi Ḥiyya’s teaching supplies stoning. -/
namespace Talmud.WoodGathererQuestions
open Catalog

def paragraph9 : List String := ["רִבִּי", "חִיָיה", "בַּר", "גַּמְדָּא", "שָׁאַל.", "מְקוֹשֵׁשׁ", "מִשּׁוּם", "מַאי", "מִיחַיֵיב.", "מִשּׁוּם", "תּוֹלֵשׁ", "אוֹ", "מִשּׁוּם", "קוֹצֵר.", "נִישְׁמְעִינָהּ", "מֵהָדָא.", "וַיִּהְיוּ", "בְנֵי", "יִשְׂרָאֵל", "בַּמִּדְבָּר", "וַיִּמְצְאוּ.", "מְלַמֵּד", "שֶּׁמְצָאוּהוּ", "תוֹלֵשׁ", "עֵצִים", "מִן", "הַקַּרְקַע."]
def paragraph10 : List String := ["רִבִּי", "חִיָיה", "בַּר", "גַּמְדָּא", "שָׁאַל.", "מְקוֹשֵׁשׁ", "בַּמֶּה", "הִיא", "מִיתָתוֹ.", "בִּסְקִילָה.", "נִישְׁמְעִינָהּ", "מֵהָדָא.", "יוֹדְעִין", "הָיוּ", "שֶׁמְקוֹשֵׁשׁ", "חַיָיב", "מִיתָה", "וְלֹא", "הָיוּ", "יוֹדְעִין", "בַּמֶּה", "הָיְתָה", "מִיתָתוֹ.", "אַשְׁכַּח", "תַּנֵי", "רִבִּי", "חִיָיה.", "הוֹצֵא", "אֶת", "הַמְקַלֵּל", "מִחוּץ", "לַמַּחֲנֶה.", "בַּמֶּה", "הָיְתָה", "מִיתָתוֹ.", "בִּסְקִילָה."]

def words : List String := paragraph9 ++ paragraph10
abbrev known (liable manner : Bool) := liable && manner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hiyya-b-gamda» then decide ((words.drop 1).take 3 = ["חִיָיה", "בַּר", "גַּמְדָּא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 51).take 3 = ["תַּנֵי", "רִבִּי", "חִיָיה."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 9).take 5 = ["מִשּׁוּם", "תּוֹלֵשׁ", "אוֹ", "מִשּׁוּם", "קוֹצֵר."]) ∧
    (a ≠ b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 39).take 11 = ["יוֹדְעִין", "הָיוּ", "שֶׁמְקוֹשֵׁשׁ", "חַיָיב", "מִיתָה", "וְלֹא", "הָיוּ", "יוֹדְעִין", "בַּמֶּה", "הָיְתָה", "מִיתָתוֹ."]) ∧
    (known true m = false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WoodGathererQuestions
