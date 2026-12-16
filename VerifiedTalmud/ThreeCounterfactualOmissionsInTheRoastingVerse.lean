import VerifiedTalmud.Catalog
/-! 7:2:5. Index the proposed allowances by singeing, parboiling and cooking before roasting. Removing one expression leaves its own proposed allowance. The third omission concerns prior cooking. Within the three separate textual arguments each expression is needed. -/
namespace Talmud.ThreeCounterfactualOmissionsInTheRoastingVerse
open Catalog

def words : List String := ["אִילּוּ", "אָמַר", "לֹא", "תאכְלוּ", "מִמֶּנּוּ", "כִּי", "אִם", "צְלִי", "אֵשׁ", "וְלֹא", "נֶאֱמַר", "נָא.", "הָיִיתִי", "אוֹמַר.", "הִיבְהֲבוּ", "וּצְלָייוֹ", "מוּתָּר.", "הֲוֵי", "צוֹרֶךְ", "הוּא", "שֶׁיֹּאמַר", "נָא.", "אוֹ", "אִילּוּ", "אָמַר.", "(לֹא)", "[אַל", "תֹּאכְלוּ]", "מִמֶּנּוּ", "כִּי", "אִם", "צְלִי", "אֵשׁ", "וְלֹא", "אָמַר", "וּבָשֵׁל.", "הָיִיתִי", "אוֹמַר.", "שְׁלָקוֹ", "וּצְלָייוֹ", "יְהֵא", "מוּתָּר.", "הֲוֵי", "צוֹרֶךְ", "הוּא", "שֶׁיֹּאמַר", "וּבָשֵׁל.", "אוֹ", "אִילּוּ", "אָמַר.", "אַל", "תֹּאכְלוּ", "מִמֶּנּוּ", "כִּי", "אִם", "צְלִי", "אֵשׁ", "וְלֹא", "אָמַר", "מְבוּשָּׁל.", "הָיִיתִי", "אוֹמַר.", "בִּישְּׁלוֹ", "וּצְלָייוֹ", "יְהֵא", "מוּתָּר.", "הֲוֵי", "צָרִיךְ", "הוּא", "שֶׁיֹּאמַר", "נָא.", "וְצָרִיךְ", "הוּא", "שֶׁיֹּאמַר", "[בָּשֵׁל.", "וְצָרִיךְ", "הוּא", "שֶׁיֹּאמַר]", "מְבוּשָּׁל."]

abbrev loopholes410 (raw cooked thorough : Bool) := [!raw,!cooked,!thorough]

theorem textualCase  :
    ((words.drop 9).take 3 = ["וְלֹא", "נֶאֱמַר", "נָא."] ∧
     (words.drop 33).take 3 = ["וְלֹא", "אָמַר", "וּבָשֵׁל."]) ∧
    (loopholes410 false true true = [true,false,false] ∧ loopholes410 true false true = [false,true,false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Bool) :
    ((words.drop 57).take 3 = ["וְלֹא", "אָמַר", "מְבוּשָּׁל."] ∧
     (words.drop 66).take 13 = ["הֲוֵי", "צָרִיךְ", "הוּא", "שֶׁיֹּאמַר", "נָא.", "וְצָרִיךְ", "הוּא", "שֶׁיֹּאמַר", "[בָּשֵׁל.", "וְצָרִיךְ", "הוּא", "שֶׁיֹּאמַר]", "מְבוּשָּׁל."]) ∧
    (loopholes410 a b c = [false,false,false] ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.ThreeCounterfactualOmissionsInTheRoastingVerse
