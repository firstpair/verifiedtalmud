import VerifiedTalmud.Catalog
/-! 36a:3–4. The first flag marks gargling with oil first, the second putting much oil into anigeron and swallowing. Gargling with oil on Shabbat is forbidden, but he may put much oil into the anigeron and swallow it. The first flag marks benefit from the food, the second a medical purpose. Though his purpose is healing, since he benefits from it he must recite a blessing. -/
namespace Talmud.OilForASoreThroat
open Catalog

def paragraph3 : List String := ["הכא", "במאי", "עסקינן", "בחושש", "בגרונו", "דתניא", "החושש", "בגרונו", "לא", "יערענו", "בשמן", "תחלה", "בשבת", "אבל", "נותן", "שמן", "הרבה", "לתוך", "אניגרון", "ובולע"]
def paragraph4 : List String := ["פשיטא", "מהו", "דתימא", "כיון", "דלרפואה", "קא", "מכוין", "לא", "לבריך", "עליה", "כלל", "קמ\"ל", "כיון", "דאית", "ליה", "הנאה", "מיניה", "בעי", "ברוכי:"]

def words : List String := paragraph3 ++ paragraph4
abbrev permittedOnShabbat (gargleFirst mixedInAnigeron : Bool) := !gargleFirst && mixedInAnigeron
abbrev needsBlessing (benefit _medicinal : Bool) := benefit

theorem textualCase (m g : Bool) :
    ((words.drop 14).take 6 = ["נותן", "שמן", "הרבה", "לתוך", "אניגרון", "ובולע"]) ∧
    (permittedOnShabbat false true = true ∧ permittedOnShabbat true m = false ∧ permittedOnShabbat g false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases g <;> decide

theorem consequence (m : Bool) :
    ((words.drop 32).take 5 = ["כיון", "דאית", "ליה", "הנאה", "מיניה"]) ∧
    (needsBlessing true m = true ∧ needsBlessing false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OilForASoreThroat
