import VerifiedTalmud.Catalog
/-! 39a:7. The first flag marks that the land animal of that name is kosher, the second that the creature lives in the sea. The donkey is not kosher on land, so its sea namesake is permitted. The ox is kosher on land, so its sea namesake is prohibited: impure becomes pure and pure impure, as Abaye’s mnemonic says. -/
namespace Talmud.SeaDonkeyAndSeaOx
open Catalog

def words : List String := ["אמר", "אביי", "האי", "חמרא", "דימא", "שרי", "תורא", "דימא", "אסיר", "וסימניך", "טמא", "טהור", "טהור", "טמא"]

abbrev seaPermitted (landKosher fromSea : Bool) : Bool := if fromSea then !landKosher else landKosher

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 4 = ["האי", "חמרא", "דימא", "שרי"]) ∧
    (seaPermitted false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 3 = ["תורא", "דימא", "אסיר"]) ∧
    (seaPermitted true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SeaDonkeyAndSeaOx
