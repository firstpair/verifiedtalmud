import VerifiedTalmud.Catalog
/-! 17b:1. As they are. Any language you understand. -/
namespace Talmud.HearInAnyTongue
open Catalog

def words : List String := ["(דברים", "ו,", "ו)", "והיו", "בהויתן", "יהו", "ורבנן", "מ\"ט", "אמר", "קרא", "(דברים", "ו,", "ד)", "שמע", "בכל", "לשון", "שאתה", "שומע"]

abbrev anyLanguage3885 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 3 = ["והיו", "בהויתן", "יהו"]) ∧
    (anyLanguage3885 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["שמע", "בכל", "לשון", "שאתה", "שומע"]) ∧
    (anyLanguage3885 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HearInAnyTongue
