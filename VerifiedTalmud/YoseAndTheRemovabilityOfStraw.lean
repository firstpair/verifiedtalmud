import VerifiedTalmud.Catalog
/-! 9:2:7. Use straw and earth as the two material labels. A default treating straw alone as removable misclassifies exactly the two inversions described in the passage. For the stated removability test, exchanging straw and earth preserves the result exactly when neither loses nor gains removability. This concerns the proposed criterion for the cover. -/
namespace Talmud.YoseAndTheRemovabilityOfStraw
open Catalog

def words : List String := ["אֵי", "זֶה", "הוּא", "קֶבֶר", "הַתְּהוֹם.", "הַמֵּת", "שֶׁנִּקְבַּר", "בְּקַשׁ", "וּבַתֵּבֶן", "וּבֶעָפָר", "וּבַצְּרוֹרוֹת.", "אֲבָל", "אִם", "נִקְבַּר", "בַּמַּיִם", "וּבָאֲפֵילָה", "וּבִנְקִיקֵי", "הַסְּלָעִים", "אֵינוֹ", "עוֹשֶׂה", "קֶבֶר", "הַתְּהוֹם.", "כְּלָלוֹ", "שֶׁלְּדָבָר.", "כָּל", "שֶׁאַתְּ", "יָכוֹל", "לְפַנּוֹתוֹ", "עוֹשֶׂה", "קֶבֶר", "הַתְּהוֹם.", "וְכָל", "שֶׁאֵי", "אַתָּה", "יָכוֹל", "לְפַנּוֹתוֹ", "אֵינוֹ", "עוֹשֶׂה", "קֶבֶר", "הַתְּהוֹם.", "וְקַשׁ", "וְתֵבֶן", "אֵין", "אַתְּ", "יָכוֹל", "לְפַנּוֹתוֹ.", "מַתְנִיתָא", "דְּלֹא", "כְרִבִּי", "יוֹסֵי.", "דְּרִבִּי", "יוֹסֵי", "אוֹמֵר.", "תֵּבֶן", "וּבִיטְּלוֹ", "בָטֵל.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְשֵׁם", "רַב", "חִסְדָּא.", "דִּבְרֵי", "הַכֹּל", "הִיא.", "מַה", "דְאָמַר", "רִבִּי", "יוֹסֵי", "בְּשֶׁבְּלָלוֹ", "בֶעָפָר.", "יֵשׁ", "תֵּבֶן", "שֶׁהוּא", "כְעָפָר", "וְעָפָר", "שֶׁהוּא", "כְתֵבֶן.", "תֵּבֶן", "שֶׁאֵין", "יָכוֹל", "לְפַנּוֹתוֹ", "הֲרֵי", "הוּא", "כְעָפָר.", "וְעָפָר", "שֶׁאַתְּ", "יָכוֹל", "לְפַנּוֹתוֹ", "הֲרֵי", "הוּא", "כְתֵבֶן.", "דְּבֵי", "רִבִּי", "יַנַּאי", "אָמְרֵי.", "חִיפָּהוּ", "מַחֲצָלוֹת", "בָּטֵל.", "אִיתָא", "חֲמֵי.", "חִיפָּהוּ", "מַחֲצָלוֹת", "לֹא", "בָטֵל.", "חִיפָּהוּ", "מַחֲצָלוֹת", "בָּטֵל.", "מִילְּאֵהוּ", "חָרִיּוֹת", "צְרִיכָה.", "רִבִּי", "זְרִיקָן", "רִבִּי", "אִמִּי", "בְשֵׁם", "רֵישׁ", "לָקִישׁ.", "אֲפִילוּ", "רֵיק."]

def materialRule (straw : Bool) := straw
def actualRule (canClear : Bool) := canClear

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 56).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rav-chisda» then decide ((words.drop 61).take 2 = ["רַב", "חִסְדָּא."]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 72).take 7 = ["יֵשׁ", "תֵּבֶן", "שֶׁהוּא", "כְעָפָר", "וְעָפָר", "שֶׁהוּא", "כְתֵבֶן."] ∧
     (words.drop 79).take 7 = ["תֵּבֶן", "שֶׁאֵין", "יָכוֹל", "לְפַנּוֹתוֹ", "הֲרֵי", "הוּא", "כְעָפָר."] ∧
     (words.drop 86).take 7 = ["וְעָפָר", "שֶׁאַתְּ", "יָכוֹל", "לְפַנּוֹתוֹ", "הֲרֵי", "הוּא", "כְתֵבֶן."]) ∧
    (materialRule s ≠ actualRule c ↔ (s = true ∧ c = false) ∨ (s = false ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (a b s : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 24).take 7 = ["כָּל", "שֶׁאַתְּ", "יָכוֹל", "לְפַנּוֹתוֹ", "עוֹשֶׂה", "קֶבֶר", "הַתְּהוֹם."] ∧
     (words.drop 31).take 9 = ["וְכָל", "שֶׁאֵי", "אַתָּה", "יָכוֹל", "לְפַנּוֹתוֹ", "אֵינוֹ", "עוֹשֶׂה", "קֶבֶר", "הַתְּהוֹם."]) ∧
    ((actualRule a = actualRule b ∧ materialRule s ≠ materialRule (!s)) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases s <;> decide

end Talmud.YoseAndTheRemovabilityOfStraw
