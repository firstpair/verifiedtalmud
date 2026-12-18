import VerifiedTalmud.Catalog
/-! 2:1:19. Those in the district of Naveh. Ṣaria and Ṭeriya. -/
namespace Talmud.TownsOfNaveh
open Catalog

def words : List String := ["אֵילּוּ", "עַיָירוֹת", "שֶׁהָיוּ", "מוּתָּרוֹת", "בִּתְחוּם", "נַבִּי.", "צור", "וצייר", "וגשמיי", "וזיויין", "ויגדי", "חטם", "ודבב", "חרבתיה", "וכרכה", "דבר", "הזרג."]

abbrev towns2593 : List String := ["Ṣaria","Ṭeriya","Jasim","Zizun","ḥṭm","Aldanba","Bar hzrg"]

theorem textualCase  :
    ((words.drop 0).take 6 = ["אֵילּוּ", "עַיָירוֹת", "שֶׁהָיוּ", "מוּתָּרוֹת", "בִּתְחוּם", "נַבִּי."]) ∧
    (towns2593.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["צור", "וצייר", "וגשמיי"]) ∧
    (towns2593.take 2 = ["Ṣaria","Ṭeriya"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TownsOfNaveh
