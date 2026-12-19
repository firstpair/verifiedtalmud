import VerifiedTalmud.Catalog
/-! 3:4:1. No possession. The flag says whether inherited; no claim needed. -/
namespace Talmud.PossessionNeedsClaim
open Catalog

def words : List String := ["משנה:", "כָּל", "חֲזָקָה", "שֶׁאֵין", "עִמָּהּ", "טַעֲנָה", "אֵינָהּ", "חֲזָקָה.", "כֵּיצַד", "אָמַר", "לוֹ", "מָה", "אַתָּה", "עוֹשֶׂה", "בְתוֹךְ", "שֶׁלִּי.", "שֶׁלֹּא", "אָמַר", "לִי", "אָדָם", "דָּבָר", "מֵעוֹלָם", "אֵינָהּ", "חֲזָקָה.", "אַתָּה", "מָכַרְתָּה", "לִי", "אַתָּה", "נָתַתָּה", "לִי", "מַתָּנָה", "הֲרֵי", "זוֹ", "חֲזָקָה.", "וְהַבָּא", "מִשּׁוּם", "יְרוּשָּׁה", "אֵינוֹ", "צָרִיךְ", "טַעֲנָה."]

abbrev claim4246 (inherited : Bool) : Bool := !inherited

theorem textualCase  :
    ((words.drop 1).take 7 = ["כָּל", "חֲזָקָה", "שֶׁאֵין", "עִמָּהּ", "טַעֲנָה", "אֵינָהּ", "חֲזָקָה."]) ∧
    (claim4246 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 6 = ["וְהַבָּא", "מִשּׁוּם", "יְרוּשָּׁה", "אֵינוֹ", "צָרִיךְ", "טַעֲנָה."]) ∧
    (claim4246 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PossessionNeedsClaim
