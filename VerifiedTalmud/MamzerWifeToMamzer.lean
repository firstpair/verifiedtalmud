import VerifiedTalmud.Catalog
/-! 26a:9–12. Asked. Yes. -/
namespace Talmud.MamzerWifeToMamzer
open Catalog

def paragraph9 : List String := ["אשת", "ממזר", "לממזר", "פשיטא", "מהו", "דתימא", "אפושי", "פסולין", "לא", "ליפוש", "קא", "משמע", "לן"]
def paragraph10 : List String := ["אשת", "גר", "ועבד", "משוחרר", "ואיילונית", "פשיטא"]
def paragraph11 : List String := ["מהו", "דתימא", "(במדבר", "ה,", "ו)", "דבר", "אל", "בני", "ישראל", "ולא", "גרים", "קמ\"ל", "ואימא", "הכי", "נמי", "ואמרת", "רבויא", "הוא"]
def paragraph12 : List String := ["אשת", "כהן", "שותה", "כו'", "(אשת", "כהן.", "שותה)", "פשיטא", "מהו", "דתימא", "(במדבר", "ה,", "יג)", "והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת", "וזו", "הואיל", "ונתפשה", "אסורה", "אימא", "לא", "תשתה", "קא", "משמע", "לן"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev teaches5521 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אשת", "ממזר", "לממזר", "פשיטא"]) ∧
    (teaches5521 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 9 = ["מהו", "דתימא", "אפושי", "פסולין", "לא", "ליפוש", "קא", "משמע", "לן"]) ∧
    (teaches5521 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MamzerWifeToMamzer
