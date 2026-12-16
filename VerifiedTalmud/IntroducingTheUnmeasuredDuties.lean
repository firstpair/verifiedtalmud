import VerifiedTalmud.Catalog
/-! 6b:15. The opening formula signals a mishna cited from elsewhere, identified as Pe’a 1:1. The heading says they have no measure. It leaves the later distinction between upper and lower bounds open. -/
namespace Talmud.IntroducingTheUnmeasuredDuties
open Catalog

def words : List String := ["תנן", "התם", "אלו", "דברים", "שאין", "להם", "שיעור"]

abbrev heading563 := words.drop 2

theorem textualCase  :
    ((words.drop 0).take 2 = ["תנן", "התם"]) ∧
    (words.take 2 = ["תנן", "התם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["אלו", "דברים", "שאין", "להם", "שיעור"]) ∧
    (heading563 = ["אלו", "דברים", "שאין", "להם", "שיעור"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntroducingTheUnmeasuredDuties
