import VerifiedTalmud.Catalog
/-! 8:2:1. Combine. The flag says whether mixing them; no. -/
namespace Talmud.LargeDateMeasure
open Catalog

def words : List String := ["משנה:", "הָאוֹכֵל", "בְּיוֹם", "הַכִּיפּוּרִים", "כְּכוֹתֶבֶת", "הַגַּסָּה", "כָּמוֹהָ", "וּכְגַרְעִינָתָהּ", "וְהַשּׁוֹתֶה", "מְלֹא", "לוּגְמָיו", "חַיָיב.", "כָּל", "הָאוֹכָלִין", "מִצְטָרְפִין", "לְכַכּוֹתֶבֶת", "וְכָל", "הַמַּשְׁקִין", "מִצְטָרְפִין", "לִמְלוֹא", "לוּגְמָיו.", "אָכַל", "וְשָׁתָה", "אֵין", "מִצְטָרְפִין:"]

abbrev combine3917 (eatAndDrink : Bool) : Bool := !eatAndDrink

theorem textualCase  :
    ((words.drop 12).take 4 = ["כָּל", "הָאוֹכָלִין", "מִצְטָרְפִין", "לְכַכּוֹתֶבֶת"]) ∧
    (combine3917 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["אָכַל", "וְשָׁתָה", "אֵין", "מִצְטָרְפִין:"]) ∧
    (combine3917 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LargeDateMeasure
