import VerifiedTalmud.Catalog
/-! 8:7:1. The flag says whether he claims a son. Not believed; shares his own part. -/
namespace Talmud.ThisIsMyBrother
open Catalog

def words : List String := ["משנה:", "הָאוֹמֵר", "זֶה", "בְנִי", "נֶאֱמָן", "זֶה", "אָחִי", "אֵינוֹ", "נֶאֱמָן", "וְיִּטּוֹל", "עִמּוֹ", "בְחֶלְקוֹ.", "מֵת", "יַחְזְרוּ", "נְכָסִים", "לִמְקוֹמָן.", "נָפְלוּ", "לוֹ", "נְכָסִים", "מִמָּקוֹם", "אַחֵר", "יִירְשׁוּ", "אֶחָיו", "עִמּוֹ.", "מִי", "שֶׁמֵּת", "וְנִמְצָא", "דִּיָיתֵיקֵי", "קְשׁוּרָה", "עַל", "יְרֵיכוֹ", "הֲרֵי", "זוֹ", "אֵינָהּ", "כְּלוּם.", "זִיכָּה", "בָהּ", "לְאַחֵר", "בֵּין", "מִן", "הַיּוֹרְשִין", "בֵּין", "שֶׁאֵין", "מִן", "הַיּוֹרְשִׁין", "דְּבָרָיו", "קַיָימִין."]

abbrev believed3130 (son : Bool) : Bool := son

theorem textualCase  :
    ((words.drop 1).take 4 = ["הָאוֹמֵר", "זֶה", "בְנִי", "נֶאֱמָן"]) ∧
    (believed3130 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["זֶה", "אָחִי", "אֵינוֹ", "נֶאֱמָן", "וְיִּטּוֹל", "עִמּוֹ", "בְחֶלְקוֹ."]) ∧
    (believed3130 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThisIsMyBrother
