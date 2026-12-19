import VerifiedTalmud.Catalog
/-! 1:2:1. Not bring. Your land. -/
namespace Talmud.SharecroppersNoBikkurim
open Catalog

def words : List String := ["משנה:", "הָאֲרִיסִין", "וְהֶחָכוֹרוֹת", "וְהַסִּיקָרִיקוֹן", "וְהַגַּזְלָן", "אֵין", "מְבִיאִין", "מֵאוֹתוֹ", "הַטַּעַם", "מִשּׁוּם", "שֶׁנֶּאֱמַר", "רֵאשִׁית", "בִּיכּוּרֵי", "אַדְמָתְךָ."]

abbrev bring5705 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 6 = ["הָאֲרִיסִין", "וְהֶחָכוֹרוֹת", "וְהַסִּיקָרִיקוֹן", "וְהַגַּזְלָן", "אֵין", "מְבִיאִין"]) ∧
    (bring5705 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["רֵאשִׁית", "בִּיכּוּרֵי", "אַדְמָתְךָ."]) ∧
    (bring5705 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SharecroppersNoBikkurim
