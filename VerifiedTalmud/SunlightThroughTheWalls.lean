import VerifiedTalmud.Catalog
/-! 7b:6–7. The first flag marks more sunlight, the second more shade. A sukka whose sunlight exceeds its shade is unfit. The first flag marks sunlight through sparse roofing, the second Rabbi Yoshiya’s view. He counts sunlight through the walls as well; the first tanna counts only the roofing. -/
namespace Talmud.SunlightThroughTheWalls
open Catalog

def paragraph6 : List String := ["ושחמתה", "מרובה", "מצלתה", "פסולה:"]
def paragraph7 : List String := ["ת\"ר", "חמתה", "מחמת", "סיכוך", "ולא", "מחמת", "דפנות", "רבי", "יאשיה", "אומר", "אף", "מחמת", "דפנות"]

def words : List String := paragraph6 ++ paragraph7
abbrev unfitSukka (sunMore shadeMore : Bool) : Bool := sunMore && !shadeMore
abbrev sunCounts (fromRoofing yoshiyaView : Bool) : Bool := fromRoofing || yoshiyaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 12).take 1 = ["יאשיה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 0).take 4 = ["ושחמתה", "מרובה", "מצלתה", "פסולה:"]) ∧
    (unfitSukka s true = false ∧ unfitSukka true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 11).take 6 = ["רבי", "יאשיה", "אומר", "אף", "מחמת", "דפנות"]) ∧
    (sunCounts r true = true ∧ sunCounts false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SunlightThroughTheWalls
