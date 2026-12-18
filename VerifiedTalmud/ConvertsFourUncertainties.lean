import VerifiedTalmud.Catalog
/-! 134b:1–2. Four. A contradiction from standing crop. -/
namespace Talmud.ConvertsFourUncertainties
open Catalog

def paragraph1 : List String := ["ראשית", "הגז", "והמתנות", "ופדיון", "הבן", "ופדיון", "פטר", "חמור", "לפטור"]
def paragraph2 : List String := ["כי", "אתא", "רבין", "אמר", "קמה", "אקמה", "רמי", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev gifts3152 : List String := ["first shearing","gifts","redeeming the son","redeeming the donkey"]

theorem textualCase  :
    ((words.drop 0).take 9 = ["ראשית", "הגז", "והמתנות", "ופדיון", "הבן", "ופדיון", "פטר", "חמור", "לפטור"]) ∧
    (gifts3152.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["כי", "אתא", "רבין", "אמר", "קמה", "אקמה", "רמי", "ליה"]) ∧
    (gifts3152.head? = some "first shearing") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertsFourUncertainties
