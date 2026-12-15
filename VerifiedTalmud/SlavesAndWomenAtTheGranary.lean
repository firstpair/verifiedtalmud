import VerifiedTalmud.Catalog
/-! 100a:6–7. The first flag says the recipient is a slave or a woman, the second that the produce is teruma. They are not given teruma at the granary. A woman is given first and sent away at once, to spare her disgrace. -/
namespace Talmud.SlavesAndWomenAtTheGranary
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "העבד", "והאשה", "אין", "חולקין", "להם", "תרומה", "בבית", "הגרנות", "ובמקום", "שחולקין", "נותנין", "לאשה", "תחלה", "ופוטרין", "אותה", "מיד", "מאי", "קאמר"]
def paragraph7 : List String := ["הכי", "קאמר", "במקום", "שחולקין", "מעשר", "עני", "נותנין", "לאשה", "תחלה", "מ\"ט", "משום", "זילותא"]

def words : List String := paragraph6 ++ paragraph7
abbrev givenAtGranary (slaveOrWoman isTeruma : Bool) : Bool := !(slaveOrWoman && isTeruma)
abbrev womanFirst (poorTithe isWoman : Bool) : Bool := poorTithe && isWoman

theorem textualCase (t : Bool) :
    ((words.drop 2).take 8 = ["העבד", "והאשה", "אין", "חולקין", "להם", "תרומה", "בבית", "הגרנות"]) ∧
    (givenAtGranary true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (w : Bool) :
    ((words.drop 22).take 7 = ["במקום", "שחולקין", "מעשר", "עני", "נותנין", "לאשה", "תחלה"]) ∧
    (womanFirst true w = w ∧ womanFirst false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SlavesAndWomenAtTheGranary
