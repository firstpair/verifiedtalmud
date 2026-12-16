import VerifiedTalmud.Catalog
/-! 55a:8–9. Use a straight cross section and measure the outward extension on each side. With no second extension only the first changes the span. Take the two sides to be opposite. Extending one boundary does not cancel the projection on the other side. -/
namespace Talmud.ProjectionsOnOppositeSidesOfTown
open Catalog

def paragraph8 : List String := ["היה", "בית", "אחד", "יוצא", "כמין", "פגום", "או", "שני", "בתים", "יוצאין", "כמין", "שני", "פגומין", "השתא", "בית", "אחד", "אמרת", "שני", "בתים", "מיבעיא"]
def paragraph9 : List String := ["לא", "צריכא", "משתי", "רוחות", "מהו", "דתימא", "מרוח", "אחת", "אמרינן", "משתי", "רוחות", "לא", "אמרינן", "קא", "משמע", "לן"]

def words : List String := paragraph8 ++ paragraph9
abbrev extent300 (width left right : Nat) := width + left + right

theorem textualCase (w a : Nat) :
    ((words.drop 0).take 13 = ["היה", "בית", "אחד", "יוצא", "כמין", "פגום", "או", "שני", "בתים", "יוצאין", "כמין", "שני", "פגומין"]) ∧
    (extent300 w a 0 - w = a) := by
  refine ⟨by decide, ?_⟩
  unfold extent300
  omega

theorem consequence (w a b : Nat) :
    ((words.drop 20).take 4 = ["לא", "צריכא", "משתי", "רוחות"] ∧
     (words.drop 29).take 7 = ["משתי", "רוחות", "לא", "אמרינן", "קא", "משמע", "לן"]) ∧
    (extent300 w a b - extent300 w a 0 = b) := by
  refine ⟨by decide, ?_⟩
  unfold extent300
  omega

end Talmud.ProjectionsOnOppositeSidesOfTown
