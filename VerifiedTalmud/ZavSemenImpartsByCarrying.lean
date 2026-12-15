import VerifiedTalmud.Catalog
/-! 66a:2. Mode 0 is contact and mode 1 is carrying. Every man’s semen imparts impurity by contact, so a zav’s is no worse, and the mishna would teach nothing new. The Gemara concludes that the semen of a zav imparts impurity even by carrying, like his discharge, which a pure man’s semen does not. -/
namespace Talmud.ZavSemenImpartsByCarrying
open Catalog

def words : List String := ["שכבת", "זרעו", "טמאה:", "למאי", "אילימא", "למגע", "מי", "גרע", "משכבת", "זרע", "דטהור", "אלא", "זרעו", "של", "זב", "מטמא", "במשא"]

abbrev imparts (ofZav : Bool) (mode : Nat) : Bool := mode == 0 || (ofZav && mode == 1)

theorem textualCase (z : Bool) :
    ((words.drop 6).take 5 = ["מי", "גרע", "משכבת", "זרע", "דטהור"]) ∧
    (imparts z 0 = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (z : Bool) :
    ((words.drop 11).take 6 = ["אלא", "זרעו", "של", "זב", "מטמא", "במשא"]) ∧
    (imparts true 1 = true ∧ imparts false 1 = false ∧ imparts z 2 = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.ZavSemenImpartsByCarrying
