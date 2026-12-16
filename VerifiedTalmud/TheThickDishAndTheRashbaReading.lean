import VerifiedTalmud.Catalog
/-! 6:1:5. Grant permission for the thick dish under the first wording. The proposed inference still needs permission to transfer the comparison across vow expressions, which the question challenges. Compare only permission for a thick dish. The printed Hebrew ends with prohibition for tavshil and permission for mevushal. The English explicitly follows Rashba and permits both. Leave the separate roast wording unresolved. -/
namespace Talmud.TheThickDishAndTheRashbaReading
open Catalog

def words : List String := ["הַנּוֹדֵר", "מִן", "הַמְבוּשָּׁל", "מָהוּ", "שֶׁיְּהֵא", "מוּתָּר", "בְּעָבֶה.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "אָסוּר", "בְמַעֲשֵׂה", "קְדֵירָה", "רַךְ", "וּמוּתָּר", "בְּעָבֶה.", "מָה", "אִם", "תַּבְשִׁיל", "שֶׁהוּא", "נֶאֱסָר", "בְּצָלוּי", "וּבְשָׁלוּק", "מוּתָּר", "בְּעָבֶה.", "מְבוּשָּׁל", "שֶׁהוּא", "מוּתָּר", "בְּצָלוּי", "וּבְשָׁלוּק", "אֵינוֹ", "דִין", "שֶׁיְּהֵא", "מוּתָּר", "בְּעָבֶה.", "וְיֵשׁ", "קַל", "וַחוֹמֶר", "בִּנְדָרִים.", "אֶלָּא", "כֵינִי.", "תַּבְשִׁיל", "שֶׁאָסוּר", "בְּצָלוּי", "וּבְשָׁלוּק", "אָסוּר", "בְּעָבֶה", "מְבוּשָּׁל.", "מְבוּשָּׁל", "שֶׁאָסוּר", "בְּצָלוּי", "וּבְשָׁלוּק", "מוּתָּר", "בְּעָבֶה."]

abbrev inference1134 (premise transfer : Bool) := premise && transfer
abbrev ending1134 (aligned dish : Bool) := aligned || !dish

theorem textualCase (t : Bool) :
    ((words.drop 16).take 9 = ["מָה", "אִם", "תַּבְשִׁיל", "שֶׁהוּא", "נֶאֱסָר", "בְּצָלוּי", "וּבְשָׁלוּק", "מוּתָּר", "בְּעָבֶה."] ∧
     (words.drop 25).take 14 = ["מְבוּשָּׁל", "שֶׁהוּא", "מוּתָּר", "בְּצָלוּי", "וּבְשָׁלוּק", "אֵינוֹ", "דִין", "שֶׁיְּהֵא", "מוּתָּר", "בְּעָבֶה.", "וְיֵשׁ", "קַל", "וַחוֹמֶר", "בִּנְדָרִים."]) ∧
    (inference1134 true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (dish : Bool) :
    ((words.drop 41).take 13 = ["תַּבְשִׁיל", "שֶׁאָסוּר", "בְּצָלוּי", "וּבְשָׁלוּק", "אָסוּר", "בְּעָבֶה", "מְבוּשָּׁל.", "מְבוּשָּׁל", "שֶׁאָסוּר", "בְּצָלוּי", "וּבְשָׁלוּק", "מוּתָּר", "בְּעָבֶה."]) ∧
    (ending1134 true dish = ending1134 false dish ↔ dish = false) := by
  refine ⟨by decide, ?_⟩
  cases dish <;> decide

end Talmud.TheThickDishAndTheRashbaReading
