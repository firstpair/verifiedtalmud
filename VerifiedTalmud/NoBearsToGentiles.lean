import VerifiedTalmud.Catalog
/-! 1:7:1. Not sold. Built with them. -/
namespace Talmud.NoBearsToGentiles
open Catalog

def words : List String := ["משנה:", "אֵין", "מוֹכְרִין", "לָהֶם", "דּוּבִּין", "וַאֲרָיוֹת", "וְכָל", "דָּבָר", "שֶׁיֶּשׁ", "בּוֹ", "נֶזֶק", "לָרַבִּים", "וְאֵין", "בּוֹנִין", "עִמָּהֶם", "בָּסִילִקִי", "גַּרְדּוֹן", "וְאִיסְטַדְיָיא", "וּבִימָה.", "אֲבָל", "בּוֹנִים", "עִמָּהֶם", "בִּימִיסְיָאוֹת", "וּמֶרְחֲצָאוֹת.", "הִגִּיעוּ", "לְכִפָּה", "שֶׁמַּעֲמִידִין", "בָּהּ", "עֲבוֹדָה", "זָרָה", "אָסוּר", "לִבְנוֹתָהּ:"]

abbrev sell4550 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 5 = ["אֵין", "מוֹכְרִין", "לָהֶם", "דּוּבִּין", "וַאֲרָיוֹת"]) ∧
    (sell4550 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["אֲבָל", "בּוֹנִים", "עִמָּהֶם", "בִּימִיסְיָאוֹת", "וּמֶרְחֲצָאוֹת."]) ∧
    (sell4550 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoBearsToGentiles
