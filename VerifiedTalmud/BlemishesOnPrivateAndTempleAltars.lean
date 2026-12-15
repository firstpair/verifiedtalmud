import VerifiedTalmud.Catalog
/-! 7a:9. The comparison concerns offerings by descendants of Noah. For their private altar the decisive defect here is a missing limb. The Rabbis reject the extension to Temple acceptance. With the two defect flags modeled here, the results diverge exactly for a lesser blemish without loss of a limb. -/
namespace Talmud.BlemishesOnPrivateAndTempleAltars
open Catalog

def words : List String := ["ורבנן", "אצטריך", "ס\"ד", "אמינא", "הואיל", "ובני", "נח", "אין", "מצווין", "אלא", "על", "מחוסר", "אבר", "בבמה", "דלהון", "דלמא", "אנן", "נמי", "נקביל", "מינהון", "קא", "משמע", "לן", "מכל", "אלה", "דלא", "מקבלינן"]

abbrev allowed (temple missingLimb minorBlemish : Bool) := !missingLimb && !(temple && minorBlemish)

theorem textualCase (m b : Bool) :
    ((words.drop 7).take 8 = ["אין", "מצווין", "אלא", "על", "מחוסר", "אבר", "בבמה", "דלהון"]) ∧
    (allowed false m b = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (m b : Bool) :
    ((words.drop 23).take 4 = ["מכל", "אלה", "דלא", "מקבלינן"]) ∧
    (allowed true m b ≠ allowed false m b ↔ m = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.BlemishesOnPrivateAndTempleAltars
