import VerifiedTalmud.Catalog
/-! 65a:2. The reply restricts this principle to an ordinance with a Torah basis. The edition supplies the speaker outside the Hebrew line. This principle imposes no requirement of parallel form. It does not forbid independently similar rules. -/
namespace Talmud.WhenOrdinancesMirrorTorahLaw
open Catalog

def words : List String := ["ואידך", "כי", "אמרינן", "כל", "דתקון", "רבנן", "כעין", "דאורייתא", "תקון", "במילתא", "דאית", "לה", "עיקר", "מה\"ת", "אבל", "מילתא", "דלית", "לה", "עיקר", "מן", "התורה", "לא"]

abbrev parallelRequired (ordinance rooted : Bool) := ordinance && rooted

theorem textualCase (r : Bool) :
    ((words.drop 3).take 11 = ["כל", "דתקון", "רבנן", "כעין", "דאורייתא", "תקון", "במילתא", "דאית", "לה", "עיקר", "מה\"ת"]) ∧
    (parallelRequired true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (o : Bool) :
    ((words.drop 14).take 8 = ["אבל", "מילתא", "דלית", "לה", "עיקר", "מן", "התורה", "לא"]) ∧
    (parallelRequired o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WhenOrdinancesMirrorTorahLaw
