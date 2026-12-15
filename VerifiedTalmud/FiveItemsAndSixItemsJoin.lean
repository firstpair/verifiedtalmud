import VerifiedTalmud.Catalog
/-! 15b:1. Items are numbered 0 meat, 1 fat, 2 flour, 3 wine, 4 oil, 5 bread. In a burnt offering the first five join together; there is no bread. In a thanks offering the bread joins as well, six items in all. -/
namespace Talmud.FiveItemsAndSixItemsJoin
open Catalog

def words : List String := ["מתני׳", "חמשה", "דברים", "בעולה", "מצטרפין", "זה", "עם", "זה", "הבשר", "והחלב", "והסולת", "והיין", "והשמן", "וששה", "בתודה", "הבשר", "והחלב", "והסולת", "והיין", "והשמן", "והלחם:"]

abbrev joins (thanks : Bool) (item : Nat) : Bool := decide (item < if thanks then 6 else 5)

theorem textualCase  :
    ((words.drop 1).take 7 = ["חמשה", "דברים", "בעולה", "מצטרפין", "זה", "עם", "זה"]) ∧
    (joins false 4 = true ∧ joins false 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 2 = ["וששה", "בתודה"]) ∧
    (joins true 5 = true ∧ joins true 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveItemsAndSixItemsJoin
