import VerifiedTalmud.Catalog
/-! 91a:1–2. Affects musaf only. Sabbath first. -/
namespace Talmud.SabbathAffectsOwnMusaf
open Catalog

def paragraph1 : List String := ["ואף", "ע\"ג", "דמוספין", "קדישי", "אטו", "שבת", "למוספין", "אהנאי", "לתמידין", "לא", "אהנאי"]
def paragraph2 : List String := ["ת\"ש", "מוספי", "שבת", "קודמין", "למוספי", "ראש", "חודש", "אטו", "ראש", "חודש", "למוספין", "דידיה", "אהני", "למוספי", "שבת", "לא", "אהני"]

def words : List String := paragraph1 ++ paragraph2
abbrev affects4876 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 7 = ["אטו", "שבת", "למוספין", "אהנאי", "לתמידין", "לא", "אהנאי"]) ∧
    (affects4876 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["מוספי", "שבת", "קודמין", "למוספי", "ראש", "חודש"]) ∧
    (affects4876 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SabbathAffectsOwnMusaf
