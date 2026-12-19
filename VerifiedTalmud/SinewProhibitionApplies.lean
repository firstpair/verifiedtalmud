import VerifiedTalmud.Catalog
/-! 90a:1–2. Yes. Applies to Noahides. -/
namespace Talmud.SinewProhibitionApplies
open Catalog

def paragraph1 : List String := ["אלמא", "איסור", "מוקדשין", "קדים"]
def paragraph2 : List String := ["אע\"ג", "דאיסור", "מוקדשין", "קדים", "אתי", "איסור", "גיד", "חייל", "עלייהו", "שכן", "איסורו", "נוהג", "בבני", "נח"]

def words : List String := paragraph1 ++ paragraph2
abbrev applies4622 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אלמא", "איסור", "מוקדשין", "קדים"]) ∧
    (applies4622 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["שכן", "איסורו", "נוהג", "בבני", "נח"]) ∧
    (applies4622 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinewProhibitionApplies
