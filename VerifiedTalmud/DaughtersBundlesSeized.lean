import VerifiedTalmud.Catalog
/-! 102b:16. Yes. Bundles seized. -/
namespace Talmud.DaughtersBundlesSeized
open Catalog

def words : List String := ["מגרע", "גרעי", "אלא", "בנותיו", "היינו", "טעמא", "כיון", "דאיתנהו", "בתנאי", "ב\"ד", "אימר", "צררי", "אתפסינהו:"]

abbrev seized4731 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 4 = ["כיון", "דאיתנהו", "בתנאי", "ב\"ד"]) ∧
    (seized4731 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["אימר", "צררי", "אתפסינהו:"]) ∧
    (seized4731 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaughtersBundlesSeized
