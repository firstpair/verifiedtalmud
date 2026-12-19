import VerifiedTalmud.Catalog
/-! 6:5:3. Verse. Doubled. -/
namespace Talmud.TwoPushesStoning
open Catalog

def words : List String := ["וּמְנַיִין", "שֶׁטָּעוּן", "סְקִילָה.", "שֶׁנֶּאֱמַר", "סָקוֹל", "יִסָּקֵל.", "וּמְנַיִין", "שֶׁטָּעוּן", "דְּחִיָיה.", "שֶׁנֶּאֱמַר", "יָרֹה", "יִיָּרֶה.", "וּמְנַיִין", "שֶׁטָּעוּן", "שְׁתֵּי", "דְּחִיּוֹת.", "תַּלְמוּד", "לוֹמַר", "יִיָּרֶה."]

abbrev pushes5192 : Nat := 2

theorem textualCase  :
    ((words.drop 3).take 3 = ["שֶׁנֶּאֱמַר", "סָקוֹל", "יִסָּקֵל."]) ∧
    (pushes5192 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["וּמְנַיִין", "שֶׁטָּעוּן", "שְׁתֵּי", "דְּחִיּוֹת."]) ∧
    (pushes5192 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPushesStoning
