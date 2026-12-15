import VerifiedTalmud.Catalog
/-! 34b:13. Rava cites the verse “living water into a vessel”: their living quality must be in the vessel. The flags mark the vessel and flowing water. Rava concludes that the water is treated as detached though it is really attached, a higher standard for consecrated items. The flag marks consecrated items. -/
namespace Talmud.RavaOnWaterAliveInTheVessel
open Catalog

def words : List String := ["אמר", "רבא", "אף", "אנן", "נמי", "תנינא", "(במדבר", "יט,", "יז)", "ונתן", "עליו", "מים", "חיים", "אל", "כלי", "שתהא", "חיותן", "בכלי", "ונתן", "אלמא", "תלושין", "נינהו", "והא", "מחוברין", "נינהו"]

abbrev alive (inVessel flowing : Bool) : Bool := inVessel && flowing
abbrev higherStandard (p : Person) (sacred : Bool) : Bool := decide (p = «rava») && sacred

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 3 = ["שתהא", "חיותן", "בכלי"]) ∧
    (alive true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 6 = ["אלמא", "תלושין", "נינהו", "והא", "מחוברין", "נינהו"]) ∧
    (higherStandard «rava» s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavaOnWaterAliveInTheVessel
