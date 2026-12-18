import VerifiedTalmud.Catalog
/-! 1:4:1. The flag says whether it is a bird. No. -/
namespace Talmud.PilgrimOfferingsByPriestsAndIsrael
open Catalog

def words : List String := ["משנה:", "יִשְׂרָאֵל", "יוֹצְאִין", "יְדֵי", "חוֹבָתָן", "בִּנְדָרִים", "וּבִנְדָבוֹת", "וּבְמַעְשַׁר", "בְּהֵמָה.", "וְהַכֹּהֲנִים", "בַּחַטָּאת", "וּבָאָשָׁם", "וּבֶחָזֶה", "וּבַשּׁוֹק", "וּבִבְכוֹר.", "אֲבָל", "לֹא", "בָעוֹפוֹת", "וְלֹא", "בַמְּנָחוֹת:"]

abbrev fulfills3049 (bird : Bool) : Bool := !bird

theorem textualCase  :
    ((words.drop 1).take 8 = ["יִשְׂרָאֵל", "יוֹצְאִין", "יְדֵי", "חוֹבָתָן", "בִּנְדָרִים", "וּבִנְדָבוֹת", "וּבְמַעְשַׁר", "בְּהֵמָה."]) ∧
    (fulfills3049 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["אֲבָל", "לֹא", "בָעוֹפוֹת", "וְלֹא", "בַמְּנָחוֹת:"]) ∧
    (fulfills3049 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PilgrimOfferingsByPriestsAndIsrael
