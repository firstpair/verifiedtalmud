import VerifiedTalmud.Catalog
/-! 1:2:9. Count days from the declaration. The Samson naziriteship starts at once and the ordinary one after thirty days. A true flag marks a naziriteship grounded in the Torah. The speaker, Rabbi Ḥinena, is not modeled because the catalog has similar names. -/
namespace Talmud.SamsonVowPrecedence
open Catalog

def words : List String := ["הֲרֵינִי", "נָזִיר", "לְאַחַר", "שְׁלֹשִׁים", "יוֹם.", "נְזִיר", "שִׁמְשׁוֹן", "נָזִיר", "מִכְּבָר.", "אָמַר", "רִבִּי", "חִינְנָא.", "מִסְתַּבְּרָא", "שֶׁתִּדְחֶה", "נְזִירוּת", "תּוֹרָה", "לִנְזִירוּת", "שִׁמְשׁוֹן.", "מַה", "טַעֲמָא.", "כֵּן", "יַעֲשֶׂה", "עַל", "תּוֹרַת", "נִזְרוֹ.", "אֶת", "שֶׁנְּזִירוּתוֹ", "תּוֹרָה.", "יָצָאת", "נְזִירוּת", "שִׁמְשׁוֹן", "שֶׁאֵינָהּ", "תּוֹרָה."]

abbrev inVerse (torah : Bool) := torah

theorem textualCase (d s : Nat) :
    ((words.drop 2).take 3 = ["לְאַחַר", "שְׁלֹשִׁים", "יוֹם."]) ∧
    (d = 30 → s = 0 → s < d) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    ((words.drop 25).take 3 = ["אֶת", "שֶׁנְּזִירוּתוֹ", "תּוֹרָה."] ∧
     (words.drop 28).take 5 = ["יָצָאת", "נְזִירוּת", "שִׁמְשׁוֹן", "שֶׁאֵינָהּ", "תּוֹרָה."]) ∧
    (inVerse t = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SamsonVowPrecedence
