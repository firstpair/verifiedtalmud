import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 83b:7. In Rav Ḥisda’s account of Rabbi Yehuda, choosing one nerve for eating requires knowing the rule and being able to identify the corresponding item. Determine when failure to sort is evidence against knowing the rule. Rav Ika bar Ḥinnana proposes that the nerves were recognized and then mixed. With the substantive rule settled, losing the identification exactly explains why separation is no longer available. -/
namespace Talmud.IdentifiedBeforeTheyWereMixed
open Catalog

def words : List String := ["ואלא", "תפשוט", "דספוקי", "מספקא", "ליה", "לר'", "יהודה", "דאי", "מיפשיט", "פשיטא", "ליה", "ההיא", "דהיתירא", "ניכליה", "ודאיסורא", "נישדייה", "למה", "ליה", "שריפה"]
def context83bp5 : List String := ["א\"א", "בשלמא", "בשר", "נינהו", "אמטו", "להכי", "בעי", "שריפה", "אלא", "אי", "אמרת", "לאו", "בשר", "נינהו", "למה", "להו", "שריפה", "א\"ר", "חסדא", "לא", "נצרכא", "אלא", "לגיד", "הנשה", "ואליבא", "דרבי", "יהודה"]
def context83bp8 : List String := ["א\"ר", "איקא", "בר", "חיננא", "כגון", "שהוכרו", "ולבסוף", "נתערבו"]
def context83bp6 : List String := ["דתניא", "ר'", "יהודה", "אומר", "אינו", "נוהג", "אלא", "באחת", "והדעת", "מכרעת", "של", "ימין"]


def sortNow (ruleKnown identified : Bool) := ruleKnown && identified
def mixedCase (known mixed : Bool) := !sortNow known (!mixed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  if p = «rav-chisda» then decide ((context83bp5.drop 18).take 6 = ["חסדא", "לא", "נצרכא", "אלא", "לגיד", "הנשה"]) else
  if p = «rav-ika-b-hinnana» then decide ((context83bp8.drop 1).take 3 = ["איקא", "בר", "חיננא"]) else
  false

theorem fork (k i : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context83bp6.drop 8).take 4 = ["והדעת", "מכרעת", "של", "ימין"] ∧
     (words.drop 7).take 9 = ["דאי", "מיפשיט", "פשיטא", "ליה", "ההיא", "דהיתירא", "ניכליה", "ודאיסורא", "נישדייה"]) ∧
    ((sortNow k i = false ↔ k = false) ↔ k = false ∨ i = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases i <;> decide

theorem mixture (m : Bool) :
    (inPassage «rav-ika-b-hinnana» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 3 = ["דספוקי", "מספקא", "ליה"] ∧
     (words.drop 16).take 3 = ["למה", "ליה", "שריפה"]) ∧
    (sortNow true true = true ∧ (mixedCase true m = true ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.IdentifiedBeforeTheyWereMixed
