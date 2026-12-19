import VerifiedTalmud.Catalog
/-! 7:8:1. Swear without a claim. The flag says whether they divided. -/
namespace Talmud.OathWithoutClaim
open Catalog

def words : List String := ["משנה:", "וְאֵילּוּ", "נִשְׁבָּעִין", "שֶׁלֹּא", "בְטַעֲנָה", "הַשּׁוּתָפִין", "וְהָאֲרִיסִין", "וְהָאֶפִּיטְרוֹפִּין", "וְהָאִשָּׁה", "הַנּוֹשְׂאָה", "וְנוֹתֶנֶת", "בְּתוֹךְ", "הַבַּיִת", "וּבֶן", "הַבָּיִת.", "אָמַר", "לוֹ", "מָה", "אַתָּה", "טוֹעֲנֵינִי", "רְצוֹנִי", "שֶׁתִּישָּׁבַע", "לִי", "חַיָיב.", "חָלְקוּ", "הַשּׁוּתָפִין", "וְהָאֲרִיסִין", "אֵין", "יָכוֹל", "לְהַשְׁבִּיעוֹ.", "נִתְגַּלְגְּלָה", "לוֹ", "שְׁבוּעָה", "מִמָּקוֹם", "אַחֵר", "מְגַלְגְּלִין", "עָלָיו", "אֶת", "הַכֹּל.", "וְהַשְּׁבִיעִית", "מְשַּׁמֶּטֶת", "אֶת", "הַשְּׁבוּעָה:"]

abbrev oath4260 (divided : Bool) : Bool := !divided

theorem textualCase  :
    ((words.drop 1).take 6 = ["וְאֵילּוּ", "נִשְׁבָּעִין", "שֶׁלֹּא", "בְטַעֲנָה", "הַשּׁוּתָפִין", "וְהָאֲרִיסִין"]) ∧
    (oath4260 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 6 = ["חָלְקוּ", "הַשּׁוּתָפִין", "וְהָאֲרִיסִין", "אֵין", "יָכוֹל", "לְהַשְׁבִּיעוֹ."]) ∧
    (oath4260 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathWithoutClaim
