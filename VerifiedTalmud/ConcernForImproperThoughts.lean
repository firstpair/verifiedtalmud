import VerifiedTalmud.Catalog
/-! 45a:4–5. The first flag selects Rabbi Yehuda rather than the Rabbis; the second the case of the suspected wife rather than the woman to be stoned. The first flag is whether she may leave the court alive; the second whether she is the one seen. -/
namespace Talmud.ConcernForImproperThoughts
open Catalog

def paragraph4 : List String := ["למימרא", "דרבנן", "חיישי", "להרהורא", "ורבי", "יהודה", "לא", "חייש", "להרהורא", "והא", "איפכא", "שמענא", "להו", "דתנן", "הכהן", "אוחז", "בבגדיה", "אם", "נקרעו", "נקרעו", "ואם", "נפרמו", "נפרמו", "עד", "שמגלה", "את", "לבה", "וסותר", "את", "שערה", "רבי", "יהודה", "אומר", "אם", "היה", "לבה", "נאה", "לא", "היה", "מגלהו", "ואם", "היה", "שערה", "נאה", "לא", "היה", "סותרו"]
def paragraph5 : List String := ["אמר", "רבה", "התם", "היינו", "טעמא", "שמא", "תצא", "מב\"ד", "זכאה", "ויתגרו", "בה", "פירחי", "כהונה", "הכא", "הא", "מקטלא", "וכי", "תימא", "אתי", "לאיתגרויי", "באחרנייתא", "אמר", "רבה", "גמירי", "אין", "יצר", "הרע", "שולט", "אלא", "במי", "שעיניו", "רואות"]

def words : List String := paragraph4 ++ paragraph5
abbrev concerned (yehuda sotahCase : Bool) := yehuda == sotahCase
abbrev risk (survives seen : Bool) := survives && seen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["ורבי", "יהודה", "לא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 4 = ["והא", "איפכא", "שמענא", "להו"]) ∧
    (concerned true true = true ∧ concerned true false = false ∧ concerned false true = false ∧ concerned false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 71).take 8 = ["אין", "יצר", "הרע", "שולט", "אלא", "במי", "שעיניו", "רואות"]) ∧
    (risk false s = false ∧ (risk true s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ConcernForImproperThoughts
