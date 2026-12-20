import VerifiedTalmud.Catalog
/-! 13:11:2. Read the initial restriction as applying while both possible bonds are present. Use the stated counterfactual to distinguish that situation from formation of the later bond. Model only changes of legal status within the passage. Hold the first relationship fixed as in the closing Mishnah case. Compare the two histories with and without a subsequent bond after the death described in the discussion. -/
namespace Talmud.ARestrictionThatOutlastsTheOtherMarriage
open Catalog

def words : List String := ["הלכה:", "מִי", "שֶׁהָיָה", "נָשׂוּי", "כול׳.", "אֲפִילוּ", "לֹא", "בָא", "עַל", "הַקְּטַנָּה", "פּוֹסֵל", "אֶת", "הַחֵרֶשֶׁת.", "שֶׁאִילּוּ", "לֹא", "בָא", "עַל", "הַקְּטַנָּה", "וָמֵתָה", "הָיָה", "מוּתָּר", "בַּחֵרֶשֶׁת.", "וְעַכְשָׁיו", "שֶׁבָּא", "עָלֶיהָ", "אֲפִילוּ", "מֵתָה", "פָּסַל", "אֶת", "הַחֵרֶשֶׁת."]
def context13s11p1 : List String := ["משנה:", "מִי", "שֶׁהָיָה", "נָשׂוּי", "לִשְׁתֵּי", "יְתוֹמוֹת", "קְטַנּוֹת", "וָמֵת.", "בָּא", "הַיָּבָם", "עַל", "הָרִאשׁוֹנָה", "וְחָזַר", "וּבָא", "עַל", "הַשְּׁנִיָיה.", "אוֹ", "שֶׁבָּא", "אָחִיו", "עַל", "הַשְּׁנִיָיה", "לֹא", "פָסַל", "אֶת", "הָרִאשׁוֹנָה", "וְכֵן", "שְׁתֵּי", "חֵרְשׁוֹת.", "קְטַנָּה", "וְחֵרֶשֶׁת", "בָּא", "הַיָּבָם", "עַל", "הַקְּטַנּה", "וְחָזַר", "וּבָא", "עַל", "הַחֵרֶשֶׁת.", "אוֹ", "שֶׁבָּא", "אָחִיו", "עַל", "הַחֵרֶשֶׁת", "לֹא", "פָסַל", "אֶת", "הַקְּטַנָה.", "בָּא", "הַיָּבָם", "עַל", "הַחֵרֶשֶׁת", "וְחָזַר", "וּבָא", "עַל", "הַקְּטַנּה", "אוֹ", "שֶׁבָּא", "אָחִיו", "עַל", "הַקְּטַנָה", "פָּסַל", "אֶת", "הַחֵרֶשֶׁת."]


def blocked (laterBond otherAlive : Bool) := laterBond || otherAlive

theorem presentAndLater (b : Bool) :
    ((context13s11p1.drop 47).take 8 = ["בָּא", "הַיָּבָם", "עַל", "הַחֵרֶשֶׁת", "וְחָזַר", "וּבָא", "עַל", "הַקְּטַנּה"] ∧
     (context13s11p1.drop 60).take 3 = ["פָּסַל", "אֶת", "הַחֵרֶשֶׁת."] ∧
     (words.drop 5).take 8 = ["אֲפִילוּ", "לֹא", "בָא", "עַל", "הַקְּטַנָּה", "פּוֹסֵל", "אֶת", "הַחֵרֶשֶׁת."] ∧
     (words.drop 13).take 9 = ["שֶׁאִילּוּ", "לֹא", "בָא", "עַל", "הַקְּטַנָּה", "וָמֵתָה", "הָיָה", "מוּתָּר", "בַּחֵרֶשֶׁת."]) ∧
    (blocked b true = true ∧ (blocked b true ≠ blocked b false ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem lastingEffect (a : Bool) :
    ((context13s11p1.drop 47).take 8 = ["בָּא", "הַיָּבָם", "עַל", "הַחֵרֶשֶׁת", "וְחָזַר", "וּבָא", "עַל", "הַקְּטַנּה"] ∧
     (context13s11p1.drop 60).take 3 = ["פָּסַל", "אֶת", "הַחֵרֶשֶׁת."] ∧
     (words.drop 22).take 8 = ["וְעַכְשָׁיו", "שֶׁבָּא", "עָלֶיהָ", "אֲפִילוּ", "מֵתָה", "פָּסַל", "אֶת", "הַחֵרֶשֶׁת."]) ∧
    (blocked true a ≠ blocked false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ARestrictionThatOutlastsTheOtherMarriage
