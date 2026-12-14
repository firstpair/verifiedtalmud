import VerifiedTalmud.Catalog
/-! 7:7:1. The first flag marks the condition, the second that defects were found. Then she is not betrothed; without the condition the betrothal stands and the mishna only takes away her ketubah. The first flag marks a hidden defect, the second a bathhouse in his town, where he could have learned of it through his female relatives. Visible defects are never grounds for a claim. -/
namespace Talmud.DefectsFoundAfterBetrothal
open Catalog

def words : List String := ["משנה:", "הַמְקַדֵּשׁ", "אֶת", "הַאִשָּׁה", "עַל", "מְנָת", "שֶׁאֵין", "עָלֶיהָ", "נְדָרִים", "וְנִמְצְאוּ", "עָלֶיהָ", "נְדָרִים", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "כְּנָסָהּ", "סְתָם", "וְנִמְצְאוּ", "עָלֶיהָ", "נְדָרִים", "תֵּצֵא", "שֶׁלֹּא", "בִכְתוּבָּה.", "עַל", "מְנָת", "שֶׁאֵין", "עָלֶיהָ", "מוּמִין", "וְנִמְצְאוּ", "בָהּ", "מוּמִין", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "כְּנָסָהּ", "סְתָם", "וְנִמְצְאוּ", "בָהּ", "מוּמִין", "תֵּצֵא", "שֶׁלֹּא", "בִכְתוּבָּה.", "שֶׁכָּל", "הַמּוּמִין", "הַפּוֹסְלִין", "בַּכֹּהֲנִים", "פּוֹסְלִין", "בַּנָּשִׁים.", "הָיוּ", "בָהּ", "מוּמִין", "וְעוֹדָהּ", "בְּבֵית", "אָבִיהָ", "הָאָב", "צָרִיךְ", "לְהָבִיא", "רְאָיָיה", "שֶׁמִּשֶׁנִתְאָרְסָה", "נוֹלְדוּ", "בָהּ", "מוּמִין", "אֵילּוּ", "וְנִסְתַּחֲפָה", "שָׂדֶהוּ.", "נִכְנְסָה", "לִרְשׁוּת", "הַבַּעַל", "הַבַּעַל", "צָרִיךְ", "לְהָבִיא", "רְאָיָיה", "שֶׁעַד", "שֶׁלֹּא", "נִתְאָרְסָה", "הָיוּ", "בָהּ", "מוּמִין", "אֵילּוּ", "וְהָיָה", "מִקְחוֹ", "מֶקַח", "טָעוּת", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "וַחֲכָמִים", "אוֹמְרִים", "בַּמֶּה", "דְּבָרִים", "אֲמוּרִים", "בְּמוּמִין", "שֶׁבַּסֵּתֶר", "אֲבָל", "בְּמוּמִין", "שֶׁבַּגָּלוּי", "אֵינוֹ", "יָכוֹל", "לִטְעוֹן.", "אִם", "יֵשׁ", "מֶרְחָץ", "עִמּוֹ", "בְּאוֹתָהּ", "הָעִיר", "אַף", "מוּמִין", "שֶׁבַּסֵּתֶר", "אֵינוֹ", "יָכוֹל", "לִטְעוֹן", "מִפְּנֵי", "שֶהוּא", "בוֹדְקָהּ", "בִּקְרוֹבוֹתָיו."]

abbrev betrothalValid (conditionNoDefects hasDefects : Bool) : Bool := !(conditionNoDefects && hasDefects)
abbrev mayClaim (hiddenDefect bathhouseInTown : Bool) : Bool := hiddenDefect && !bathhouseInTown

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 81).take 3 = ["דִּבְרֵי", "רִבִּי", "מֵאִיר."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 9 = ["עַל", "מְנָת", "שֶׁאֵין", "עָלֶיהָ", "מוּמִין", "וְנִמְצְאוּ", "בָהּ", "מוּמִין", "אֵינָהּ"]) ∧
    (betrothalValid true true = false ∧ betrothalValid false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 97).take 11 = ["אִם", "יֵשׁ", "מֶרְחָץ", "עִמּוֹ", "בְּאוֹתָהּ", "הָעִיר", "אַף", "מוּמִין", "שֶׁבַּסֵּתֶר", "אֵינוֹ", "יָכוֹל"]) ∧
    (mayClaim true false = true ∧ mayClaim true true = false ∧ mayClaim false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DefectsFoundAfterBetrothal
