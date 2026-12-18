import VerifiedTalmud.Catalog
/-! 10:12:1. The flags say whether in the Temple and whether new. Forbidden everywhere. -/
namespace Talmud.TyingStringsInTheTemple
open Catalog

def words : List String := ["משנה:", "קוֹשְׁרִין", "נִימִין", "בַמִּקְדָּשׁ", "אֲבָל", "לֹא", "בַמְּדִינָה", "אִם", "בַּתְּחִילֶָּה", "כָּאן", "וְכָאן", "אָסוּר.", "חוֹתְכִין", "יַבֶּלֶת", "בַּמִּקְדָּשׁ", "אֲבָל", "לֹא", "בַמְּדִינָה", "אִם", "בַּכֶּלִי", "כָּאן", "וְכָאן", "אָסוּר:"]

abbrev permitted2810 (temple new : Bool) : Bool := temple && !new

theorem textualCase  :
    ((words.drop 1).take 6 = ["קוֹשְׁרִין", "נִימִין", "בַמִּקְדָּשׁ", "אֲבָל", "לֹא", "בַמְּדִינָה"]) ∧
    (permitted2810 true false = true ∧ permitted2810 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["אִם", "בַּתְּחִילֶָּה", "כָּאן", "וְכָאן", "אָסוּר."]) ∧
    (permitted2810 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TyingStringsInTheTemple
