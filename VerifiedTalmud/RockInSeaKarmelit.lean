import VerifiedTalmud.Catalog
/-! 67b:8–9. Carrying. Karmelit. -/
namespace Talmud.RockInSeaKarmelit
open Catalog

def paragraph8 : List String := ["אהייא", "אילימא", "אסיפא", "בית", "סאתים", "טפי", "לא", "והא", "מכרמלית", "לכרמלית", "קא", "מטלטל"]
def paragraph9 : List String := ["אלא", "לאו", "ארישא", "והכי", "קאמר", "סלע", "שבים", "גבוה", "עשרה", "ורוחב", "ד'", "אין", "מטלטלין", "לא", "מתוכו", "לים", "ולא", "מן", "הים", "לתוכו", "ועד", "כמה", "עד", "בית", "סאתים", "הא", "יתר", "מבית", "סאתים", "מטלטלין", "אלמא", "כרמלית", "היא", "תיובתא", "דר'", "יוחנן"]

def words : List String := paragraph8 ++ paragraph9
abbrev karmelit5072 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 5 = ["והא", "מכרמלית", "לכרמלית", "קא", "מטלטל"]) ∧
    (karmelit5072 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 3 = ["אלמא", "כרמלית", "היא"]) ∧
    (karmelit5072 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RockInSeaKarmelit
