import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 53a:6–9. The first flag marks that the verse writes rebikha for that offering and the second that it was brought as rebikha. Where rebikha is written it is the mitzva; elsewhere one may bring rebikha or matza. The first flag marks a leavened meal offering and the second Ravina’s reading that the verse only makes the baker transgress a prohibition. On that reading the offering would stay valid; the Gemara answers from the word tihye that matza is required. -/
namespace Talmud.ScaldedFlourAndAMereProhibition
open Catalog

def paragraph6 : List String := ["מתקיף", "לה", "רב", "נחמן", "בר", "יצחק", "ואימא", "לא", "תאפה", "חמץ", "אלא", "חלוט", "חלוט", "מאי", "ניהו", "רביכה", "אי", "דאיכא", "רביכה", "כתיב", "בה", "רביכה", "והא", "לא", "כתיב", "בה", "רביכה"]
def paragraph7 : List String := ["ואימא", "דכתיב", "בה", "רביכה", "מצוה", "ברביכה", "ודלא", "כתיב", "בה", "רביכה", "אי", "בעי", "רביכה", "לייתי", "אי", "בעי", "מצה", "לייתי"]
def paragraph8 : List String := ["מתקיף", "לה", "רבינא", "ואימא", "לא", "תאפה", "חמץ", "למיקם", "גברא", "בלאו", "בעלמא", "ואיפסולי", "לא", "מיפסלא"]
def paragraph9 : List String := ["אלא", "מנלן", "כדתניא", "מצה", "יכול", "מצוה", "תלמוד", "לומר", "תהיה", "הכתוב", "קבעה", "חובה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev fulfilsMitzva (rebikhaWritten broughtRebikha : Bool) := !rebikhaWritten || broughtRebikha
abbrev disqualified (leavened onlyProhibition : Bool) := leavened && !onlyProhibition

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «ravina-(i)» then decide ((words.drop 45).take 3 = ["מתקיף", "לה", "רבינא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 31).take 2 = ["מצוה", "ברביכה"]) ∧
    (fulfilsMitzva true r = r ∧ fulfilsMitzva false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 52).take 4 = ["למיקם", "גברא", "בלאו", "בעלמא"]) ∧
    (disqualified true o = !o ∧ disqualified false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ScaldedFlourAndAMereProhibition
