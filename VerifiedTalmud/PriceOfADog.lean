import VerifiedTalmud.Catalog
/-! 30a:6. Asked. Lamb for dog. -/
namespace Talmud.PriceOfADog
open Catalog

def words : List String := ["מתני׳", "ואיזהו", "מחיר", "כלב", "האומר", "לחבירו", "הוליך", "טלה", "זה", "תחת", "כלב"]

abbrev price4541 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 3 = ["ואיזהו", "מחיר", "כלב"]) ∧
    (price4541 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["הוליך", "טלה", "זה", "תחת", "כלב"]) ∧
    (price4541 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriceOfADog
