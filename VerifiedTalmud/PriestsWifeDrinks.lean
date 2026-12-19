import VerifiedTalmud.Catalog
/-! 4:4:1. Drinks. Minor. -/
namespace Talmud.PriestsWifeDrinks
open Catalog

def words : List String := ["משנה:", "אֵשֶׁת", "כֹּהֵן", "שׁוֹתָה", "וּמוּתֶּרֶת", "לְבַעֲלָהּ", "אֵשֶׁת", "סָרִיס", "שׁוֹתָה.", "עַל", "יְדֵי", "כָל", "הָעֲרָיוֹת", "מְקַנִּין", "חוּץ", "מִן", "הַקָּטָן", "וּמִמִּי", "שֶׁאֵינוֹ", "אִישׁ."]

abbrev drinks5394 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["אֵשֶׁת", "כֹּהֵן", "שׁוֹתָה", "וּמוּתֶּרֶת", "לְבַעֲלָהּ"]) ∧
    (drinks5394 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["חוּץ", "מִן", "הַקָּטָן", "וּמִמִּי", "שֶׁאֵינוֹ", "אִישׁ."]) ∧
    (drinks5394 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsWifeDrinks
