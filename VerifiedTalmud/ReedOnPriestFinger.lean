import VerifiedTalmud.Catalog
/-! 10:13:1. The flag says whether in the Temple. Not. -/
namespace Talmud.ReedOnPriestFinger
open Catalog

def words : List String := ["משנה:", "כֹּהֵן", "שֶׁלָּקָה", "בְאֶצְבָּעוֹ", "כּוֹרֵךְ", "עָלֶיהָ", "גֶמִי", "בַמִּקְדָּשׁ", "אֲבָל", "לֹא", "בַמְּדִינָה", "אִם", "לֹא", "הוֹצִיא", "דָם", "כָּאן", "וְכָאן", "אָסוּר.", "בּוֹזְקִין", "מֶלַח", "עַל", "גַּבֵּי", "הַכֶּבֶשׁ", "בִּשְׁבִיל", "שֶׁלֹּא", "יַחֲלִיק", "וּמְמַלִּין", "מִבּוֹר", "הַגּוֹלָה", "בַּגַּלְגַּל", "בַּשַּׁבָּת", "מִבּוֹר", "הַגָּדוֹל", "וּמִבְּאֵר", "הַקַּר", "בְּיוֹם", "טוֹב:"]

abbrev permitted5329 (temple : Bool) : Bool := temple

theorem textualCase  :
    ((words.drop 4).take 4 = ["כּוֹרֵךְ", "עָלֶיהָ", "גֶמִי", "בַמִּקְדָּשׁ"]) ∧
    (permitted5329 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["אֲבָל", "לֹא", "בַמְּדִינָה"]) ∧
    (permitted5329 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReedOnPriestFinger
