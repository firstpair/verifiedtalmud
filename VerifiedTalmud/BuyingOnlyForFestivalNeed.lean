import VerifiedTalmud.Catalog
/-! 2:4:1. The flag says whether for festival need. Festival need. -/
namespace Talmud.BuyingOnlyForFestivalNeed
open Catalog

def words : List String := ["משנה:", "אֵין", "לוֹקְחִין", "בָּתִּים", "עֲבָדִים", "וּבְהֵמָה", "וָאֲבָנִים", "אֶלָּא", "לְצוֹרֶךְ", "הַמּוֹעֵד", "אוֹ", "לְצוֹרֶךְ", "הַמּוֹכֵר", "שֶׁאֵין", "לוֹ", "מַה", "יֹּאכַל.", "אֵין", "מְפַנִּין", "מִבַּיִת", "לְבַיִת", "אֲבָל", "מְפַנֶּה", "הוּא", "לַחֲצֵרוֹ", "מִפְּנֵי", "שֶׁשִּׂמְחָה", "הִיא", "לוֹ.", "אֵין", "מְבִיאִין", "כֵּלִים", "מִבֵּית", "הָאוּמָּן", "אִם", "חוֹשֵׁשׁ", "לָהֶן", "מְפַנָּן", "לְחָצֵר", "אַחֶרֶת:"]

abbrev buy4712 (festivalNeed : Bool) : Bool := festivalNeed

theorem textualCase  :
    ((words.drop 1).take 5 = ["אֵין", "לוֹקְחִין", "בָּתִּים", "עֲבָדִים", "וּבְהֵמָה"]) ∧
    (buy4712 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["אֶלָּא", "לְצוֹרֶךְ", "הַמּוֹעֵד"]) ∧
    (buy4712 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuyingOnlyForFestivalNeed
