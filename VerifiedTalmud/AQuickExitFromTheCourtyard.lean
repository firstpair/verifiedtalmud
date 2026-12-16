import VerifiedTalmud.Catalog
/-! 2:3:1. Assume impurity arose in the courtyard and compare routes without bowing or delay. At least one of the two facts must have been forgotten for this model. Treat bowing and waiting long enough to bow as independent grounds in the aligned reading. -/
namespace Talmud.AQuickExitFromTheCourtyard
open Catalog

def words : List String := ["משנה:", "נִטְמָא", "בָעֲזָרָה", "וְנֶעֶלְמָה", "מִמֶּנּוּ", "הַטּוּמְאָה", "וְזָכוּר", "לַמִּקְדָשׁ", "נֶעֱלַם", "מִמֶּנּוּ", "הַמִּקְדָּשׁ", "וְזָכוּר", "לַטּוּמְאָה.", "נֶעֱלַם", "מִמֶּנּוּ", "זֶה", "וָזֶה.", "וְהִשְׁתַּחֲוָה", "אוֹ", "שֶׁשָּׁהָה", "בִכְדֵי", "הִשְׁתַּחֲוָיָה.", "וּבָא", "לוֹ", "בָאֲרוּכָּה", "חַיָּיב", "וּבַקְּצָרָה", "פָּטוּר.", "זוֹ", "הִיא", "מִצְוַת", "עֲשֵׂה", "שֶׁבַּמִּקְדָּש", "שֶׁאֵין", "חַיָּיבִין", "עָלֶיהָ:"]

abbrev liable1205 (forgotImpurity forgotSanctuary bowed delayed longWay : Bool) := (forgotImpurity || forgotSanctuary) && (bowed || delayed || longWay)

theorem textualCase (i s : Bool) :
    ((words.drop 1).take 16 = ["נִטְמָא", "בָעֲזָרָה", "וְנֶעֶלְמָה", "מִמֶּנּוּ", "הַטּוּמְאָה", "וְזָכוּר", "לַמִּקְדָשׁ", "נֶעֱלַם", "מִמֶּנּוּ", "הַמִּקְדָּשׁ", "וְזָכוּר", "לַטּוּמְאָה.", "נֶעֱלַם", "מִמֶּנּוּ", "זֶה", "וָזֶה."] ∧
     (words.drop 22).take 6 = ["וּבָא", "לוֹ", "בָאֲרוּכָּה", "חַיָּיב", "וּבַקְּצָרָה", "פָּטוּר."]) ∧
    (liable1205 i s false false true = true ↔ i = true ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence (b d : Bool) :
    ((words.drop 13).take 15 = ["נֶעֱלַם", "מִמֶּנּוּ", "זֶה", "וָזֶה.", "וְהִשְׁתַּחֲוָה", "אוֹ", "שֶׁשָּׁהָה", "בִכְדֵי", "הִשְׁתַּחֲוָיָה.", "וּבָא", "לוֹ", "בָאֲרוּכָּה", "חַיָּיב", "וּבַקְּצָרָה", "פָּטוּר."]) ∧
    (liable1205 true true b d false = false ↔ b = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

end Talmud.AQuickExitFromTheCourtyard
