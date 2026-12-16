import VerifiedTalmud.Catalog
/-! 1:1:2. The rejected reading would restore the original permission. The accepted reading makes the last stage obligatory. The initial permission and intervening prohibition are common. The command distinguishes the final stage. -/
namespace Talmud.PermissionRestoredAsACommand
open Catalog

def words : List String := ["הלכה:", "חֲמֵשׁ", "עֶשְׂרֵה", "נָשִׁים", "פּוֹטְרוֹת", "צָרוֹתֵיהֶן", "כול׳.", "כְּתִיב", "מַצּוֹת", "תֵּאָכֵל.", "לְפִי", "שֶׁהָיְתָה", "בִּכְלַל", "הֵיתֵר", "וְנֶאֶסְרָה", "וְחָזְרָה", "וְהוּתְּרָה.", "יָכוֹל", "תַּחֲזוֹר", "לְהֵיתֵירָהּ", "הָרִאשׁוֹן.", "תַּלמוּד", "לוֹמַר", "מַצּוֹת", "תֵּאָכֵל.", "מִצְוָה.", "כְּיוֹצֵא", "בוֹ", "יְבָמָהּ", "יָבוֹא", "עָלֶיהָ.", "מִצְוָה.", "לְפִי", "שֶׁהָיְתָה", "בִּכְלַל", "הֵיתֵר", "וְנֶאֶסְרָה", "וְחָזְרָה", "וְהוּתְּרָה.", "יָכוֹל", "תַּחֲזוֹר", "לְהֵיתֵירָהּ", "הָרִאשׁוֹן.", "תַּלְמוּד", "לוֹמַר", "יְבָמָהּ", "יָבֹא", "עָלֶיהָ.", "מִצְוָה."]

abbrev stages514 (command : Bool) := ["permitted","forbidden",if command then "required" else "permitted"]

theorem textualCase  :
    ((words.drop 7).take 3 = ["כְּתִיב", "מַצּוֹת", "תֵּאָכֵל."] ∧
     (words.drop 17).take 4 = ["יָכוֹל", "תַּחֲזוֹר", "לְהֵיתֵירָהּ", "הָרִאשׁוֹן."] ∧
     (words.drop 21).take 5 = ["תַּלמוּד", "לוֹמַר", "מַצּוֹת", "תֵּאָכֵל.", "מִצְוָה."]) ∧
    ((stages514 false).head? = (stages514 false).getLast? ∧ (stages514 true).getLast? = some "required") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 26).take 6 = ["כְּיוֹצֵא", "בוֹ", "יְבָמָהּ", "יָבוֹא", "עָלֶיהָ.", "מִצְוָה."] ∧
     (words.drop 43).take 6 = ["תַּלְמוּד", "לוֹמַר", "יְבָמָהּ", "יָבֹא", "עָלֶיהָ.", "מִצְוָה."]) ∧
    ((stages514 c).take 2 = ["permitted","forbidden"] ∧ ((stages514 c).getLast? = some "required" ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PermissionRestoredAsACommand
