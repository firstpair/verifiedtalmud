import VerifiedTalmud.Catalog
/-! 13a:1–2. Not refuted. Also. -/
namespace Talmud.GuiltOfferingToo
open Catalog

def paragraph1 : List String := ["צד", "כרת", "לא", "פריך"]
def paragraph2 : List String := ["אשם", "נמי", "לייתי"]

def words : List String := paragraph1 ++ paragraph2
abbrev refuted4776 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["צד", "כרת", "לא", "פריך"]) ∧
    (refuted4776 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["אשם", "נמי", "לייתי"]) ∧
    (refuted4776 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuiltOfferingToo
