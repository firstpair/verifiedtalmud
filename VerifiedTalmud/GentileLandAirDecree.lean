import VerifiedTalmud.Catalog
/-! 15b:1. Burn. Air suspended. -/
namespace Talmud.GentileLandAirDecree
open Catalog

def words : List String := ["אלא", "אתו", "אינהו", "גזור", "אגושא", "לשרוף", "ואאוירא", "ולא", "כלום", "ואתו", "רבנן", "דפ'", "שנה", "גזור", "אאוירא", "לתלות"]

abbrev suspend5375 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 6 = ["גזור", "אגושא", "לשרוף", "ואאוירא", "ולא", "כלום"]) ∧
    (suspend5375 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 7 = ["ואתו", "רבנן", "דפ'", "שנה", "גזור", "אאוירא", "לתלות"]) ∧
    (suspend5375 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileLandAirDecree
