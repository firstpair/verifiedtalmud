import VerifiedTalmud.Catalog
/-! 2:9:6. When buying them; the first flag is a purchase, the second eating them at another person’s table. Yes, without worry: eating at another’s table needs no certification. -/
namespace Talmud.FiveThingsBoughtFromAnExpert
open Catalog

def words : List String := ["תַּנֵּי.", "אֵין", "לוֹקְחִין", "מֵעֵי", "דָגִים", "וְקִירְבֵי", "דָגִים", "אֶלָּא", "עַל", "פִּי", "מוּמְחֶה.", "אֵין", "לוֹקְחִין", "תְּכֵלֶת", "אֶלָּא", "עַל", "פִּי", "מוּמְחֶה.", "אֵין", "לוֹקְחִין", "גְּבִינָה", "ותינייקי", "אֶלָּא", "עַל", "פִּי", "מוּמְחֶה.", "אֵין", "לוֹקָחִין", "יָיִן", "בְּסוּרִיָּא", "אֶלָּא", "עַל", "פִּי", "מוּמְחֶה.", "אֵין", "לוֹקְחִין", "בָּשָׂר", "שֶׁאֵין", "בּוֹ", "סֵימָן", "אֶלָּא", "עַל", "פִּי", "מוּמְחֶה.", "וְכוּלָּן", "נֶאֱכָלִין", "אֶצֶל", "מִי", "שֶׁאֵינוֹ", "מוּמְחֶה", "וְאֵינוֹ", "חוֹשֵׁשׁ."]

abbrev needsExpert (buying atHost : Bool) : Bool := buying && !atHost

theorem textualCase (b : Bool) :
    ((words.drop 11).take 7 = ["אֵין", "לוֹקְחִין", "תְּכֵלֶת", "אֶלָּא", "עַל", "פִּי", "מוּמְחֶה."]) ∧
    (needsExpert b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 44).take 8 = ["וְכוּלָּן", "נֶאֱכָלִין", "אֶצֶל", "מִי", "שֶׁאֵינוֹ", "מוּמְחֶה", "וְאֵינוֹ", "חוֹשֵׁשׁ."]) ∧
    (needsExpert b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FiveThingsBoughtFromAnExpert
