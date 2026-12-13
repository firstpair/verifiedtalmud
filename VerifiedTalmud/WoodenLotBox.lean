import VerifiedTalmud.Catalog
/-! 39a:9. Rava describes the receptacle used in drawing the lots. -/
namespace Talmud.WoodenLotBox
open Catalog

def words : List String := ["אמר", "רבא", "קלפי", "של", "עץ", "היתה", "ושל", "חול", "היתה", "ואינה", "מחזקת", "אלא", "שתי", "ידים"]

def description (p : Person) := if p = «rava» then words.drop 2 else []
theorem material : (description «rava»).take 7 = ["קלפי","של","עץ","היתה","ושל","חול","היתה"] := by decide
theorem capacity : (description «rava»).drop 7 = ["ואינה","מחזקת","אלא","שתי","ידים"] := by decide

end Talmud.WoodenLotBox
