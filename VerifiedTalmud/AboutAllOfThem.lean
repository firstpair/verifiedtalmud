import VerifiedTalmud.Catalog
/-! 2:8:4. About all the herbs. About all of them. -/
namespace Talmud.AboutAllOfThem
open Catalog

def words : List String := ["וְכֵן", "שָׁמַעְתִּי", "מִמֶּנּוּ", "שֶׁיוֹצְאִין", "בְּעַרְקְבָנִין", "בַּפֶּסַח.", "הֲוִינָן", "סָבְרִין", "מֵימַר.", "בְּעַרְקְבָנִין.", "אַשְׁכַּח", "תַּנֵּי.", "עַל", "כּוּלְּהֹן."]

abbrev scope3136 : String := "all"

theorem textualCase  :
    ((words.drop 0).take 6 = ["וְכֵן", "שָׁמַעְתִּי", "מִמֶּנּוּ", "שֶׁיוֹצְאִין", "בְּעַרְקְבָנִין", "בַּפֶּסַח."]) ∧
    (scope3136 = "all") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["אַשְׁכַּח", "תַּנֵּי.", "עַל", "כּוּלְּהֹן."]) ∧
    (scope3136 = "all") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AboutAllOfThem
