import VerifiedTalmud.Catalog
/-! 37a:16–19. The flags mark a visible blemish, a permanent one, one that stops the animal’s work, and the stricter reading. The particulars lame and blind are visible and permanent, so everything like them qualifies. A blemish need not stop the animal’s work, for the mishna lets a nicked ear qualify; the stricter reading would exclude it. -/
namespace Talmud.VisiblePermanentBlemishes
open Catalog

def paragraph16 : List String := ["גמ׳", "אמאי", "(דברים", "טו", "כא)", "פסח", "ועור", "כתיב"]
def paragraph17 : List String := ["כתיב", "נמי", "(דברים", "טו,", "כא)", "כי", "יהיה", "בו", "מום", "ואימא", "כי", "יהיה", "בו", "מום", "כלל", "פסח", "או", "עור", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "פסח", "ועור", "אין", "מידי", "אחרינא", "לא"]
def paragraph18 : List String := ["(דברים", "טו,", "כא)", "כל", "מום", "רע", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "מומין", "שבגלוי", "ואינן", "חוזרין", "אף", "כל", "מומין", "שבגלוי", "ואינן", "חוזרין"]
def paragraph19 : List String := ["ואימא", "מה", "הפרט", "מפורש", "מומין", "שבגלוי", "ובוטל", "ממלאכתו", "ואינו", "חוזר", "אף", "כל", "מומין", "שבגלוי", "ובוטל", "ממלאכתו", "ואינו", "חוזר", "אלמה", "תנן", "נפגמה", "אזנו", "מן", "החסחוס", "ולא", "מן", "העור"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev qualifies (visible permanent stopsWork strictReading : Bool) := visible && permanent && (!strictReading || stopsWork)

theorem textualCase (w p r v : Bool) :
    ((words.drop 60).take 4 = ["מומין", "שבגלוי", "ואינן", "חוזרין"]) ∧
    (qualifies true true w false = true ∧ qualifies false p w r = false ∧ qualifies v false w r = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> cases r <;> cases v <;> decide

theorem consequence (r : Bool) :
    ((words.drop 76).take 4 = ["ובוטל", "ממלאכתו", "ואינו", "חוזר"]) ∧
    (qualifies true true false true = false ∧ qualifies true true true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.VisiblePermanentBlemishes
