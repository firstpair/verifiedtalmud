import VerifiedTalmud.Catalog
/-! 66a:17. The particular rationale offered for a widow of priestly origin does not apply to the Israelite widow. The flag marks priestly origin. The decree covers the entire category of widows once justified for either of the two origins. The model tests this ground of coverage only. -/
namespace Talmud.WidowhoodWithoutDistinguishingOrigin
open Catalog

def words : List String := ["תינח", "אלמנה", "כהנת", "אלמנה", "בת", "ישראל", "מאי", "איכא", "למימר", "באלמנותה", "לא", "פליגי", "רבנן"]

abbrev localReason (priestly : Bool) := priestly
abbrev covered (widow priestly : Bool) := widow && (localReason priestly || localReason (!priestly))

theorem textualCase  :
    ((words.drop 0).take 9 = ["תינח", "אלמנה", "כהנת", "אלמנה", "בת", "ישראל", "מאי", "איכא", "למימר"]) ∧
    (localReason true = true ∧ localReason false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 9).take 4 = ["באלמנותה", "לא", "פליגי", "רבנן"]) ∧
    (covered true p = true ∧ covered true p = covered true (!p)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WidowhoodWithoutDistinguishingOrigin
