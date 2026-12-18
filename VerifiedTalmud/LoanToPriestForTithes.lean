import VerifiedTalmud.Catalog
/-! 3:7:1. The flag says whether he knows they died. He needs the heirs’ permission. -/
namespace Talmud.LoanToPriestForTithes
open Catalog

def words : List String := ["משנה:", "הַמַּלְוֶה", "מָעוֹת", "אֶת", "הַכֹּהֵן", "וְאֶת", "הַלֵּוִי", "וְאֶת", "הֶעָנִי", "לִהְיוֹת", "מַפְרִישׁ", "עֲלֵיהֶן", "מֵחֶלְקָן", "מַפְרִישׁ", "עֲלֵיהֶן", "בְּחֶזְקַת", "שֶׁהֵן", "קַיָימִין", "וְאֵינוֹ", "חוֹשֵׁשׁ", "שֶׁמָּא", "מֵת", "כֹּהֵן", "אוֹ", "לֵוִי", "אוֹ", "הֶעֱשִׁיר", "הֶעָנִי.", "מֵתוּ", "צָרִיךְ", "לִיטּוֹל", "רְשׁוּת", "מִן", "הַיּוֹרְשִׁין.", "אִם", "הִלְוָום", "בִּפְנֵי", "בֵית", "דִּין", "אֵינוֹ", "צָרִיךְ", "לִיטּוֹל", "רְשׁוּת."]

abbrev presumedAlive2811 (died : Bool) : Bool := !died

theorem textualCase  :
    ((words.drop 13).take 5 = ["מַפְרִישׁ", "עֲלֵיהֶן", "בְּחֶזְקַת", "שֶׁהֵן", "קַיָימִין"]) ∧
    (presumedAlive2811 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 6 = ["מֵתוּ", "צָרִיךְ", "לִיטּוֹל", "רְשׁוּת", "מִן", "הַיּוֹרְשִׁין."]) ∧
    (presumedAlive2811 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoanToPriestForTithes
