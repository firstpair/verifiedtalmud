import VerifiedTalmud.Catalog
/-! 41a:11. Added tekhelet early. They were strict on themselves. -/
namespace Talmud.PiousOnesStringent
open Catalog

def words : List String := ["לימא", "מסייע", "ליה", "חסידים", "הראשונים", "כיון", "שארגו", "בה", "שלש", "היו", "מטילין", "בה", "תכלת", "שאני", "חסידים", "דמחמרי", "אנפשייהו"]

abbrev proof3871 : Bool := false

theorem textualCase  :
    ((words.drop 3).take 10 = ["חסידים", "הראשונים", "כיון", "שארגו", "בה", "שלש", "היו", "מטילין", "בה", "תכלת"]) ∧
    (proof3871 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["שאני", "חסידים", "דמחמרי", "אנפשייהו"]) ∧
    (proof3871 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiousOnesStringent
