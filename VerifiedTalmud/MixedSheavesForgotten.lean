import VerifiedTalmud.Catalog
/-! 6:3:8. One forgotten. Not forgotten yet. -/
namespace Talmud.MixedSheavesForgotten
open Catalog

def words : List String := ["שָׂדֶה", "שֶׁעוֹמָרֶיהָ", "מְעוּרְבָבִין", "וְשָׁכַח", "אֶחָד", "מֵהֶן", "אֵינוֹ", "שִׁכְחָה", "עַד", "שֶׁיִּטּוֹל", "אֶת", "סְבִיבוֹתָיו."]

abbrev forgotten4559 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["שָׂדֶה", "שֶׁעוֹמָרֶיהָ", "מְעוּרְבָבִין", "וְשָׁכַח", "אֶחָד", "מֵהֶן"]) ∧
    (forgotten4559 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["אֵינוֹ", "שִׁכְחָה", "עַד", "שֶׁיִּטּוֹל", "אֶת", "סְבִיבוֹתָיו."]) ∧
    (forgotten4559 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MixedSheavesForgotten
