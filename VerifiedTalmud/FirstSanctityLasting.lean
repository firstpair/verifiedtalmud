import VerifiedTalmud.Catalog
/-! 32b:5–7. The first flag is the view that the first sanctification lasts, the second that the land’s sanctity lapsed in the meantime. The second teaching in the name of Rabbi Yishmael son of Rabbi Yose extends the list to every city with a tradition of a wall from Joshua’s time. -/
namespace Talmud.FirstSanctityLasting
open Catalog

def paragraph5 : List String := ["תניא", "ר'", "ישמעאל", "בר'", "יוסי", "למה", "מנו", "חכמים", "את", "אלו", "שכשעלו", "בני", "הגולה", "מצאו", "אלו", "וקידשום", "אבל", "ראשונות", "בטלו", "משבטלה", "קדושת", "הארץ", "קסבר", "קדושה", "ראשונה", "קידשה", "לשעתה", "ולא", "קידשה", "לעתיד", "לבא"]
def paragraph6 : List String := ["ורמינהי", "א\"ר", "ישמעאל", "בר'", "יוסי", "וכי", "אלו", "בלבד", "היו", "והלא", "כבר", "נאמר", "(דברים", "ג,", "ד)", "ששים", "עיר", "כל", "חבל", "ארגוב", "כל", "אלה", "ערים", "בצורות", "אלא", "למה", "מנו", "חכמים", "את", "אלו", "שכשעלו", "בני", "הגולה", "מצאו", "אלו", "וקידשום", "קידשום", "הא", "אמרינן", "דלא", "צריך", "לקדושינהו", "אלא", "מנאום"]
def paragraph7 : List String := ["ולא", "אלו", "בלבד", "אלא", "כל", "שתעלה", "לך", "מסורת", "בידך", "מאבותיך", "שמוקפת", "חומה", "מימות", "יהושע", "בן", "נון", "כל", "מצות", "הללו", "נוהגות", "בה", "מפני", "שקדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev holyNow (lasting destroyed : Bool) := lasting || !destroyed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 2).take 3 = ["ישמעאל", "בר'", "יוסי"]) else
  if p = «joshua» then decide ((words.drop 88).take 3 = ["יהושע", "בן", "נון"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 23).take 8 = ["קדושה", "ראשונה", "קידשה", "לשעתה", "ולא", "קידשה", "לעתיד", "לבא"]) ∧
    (holyNow false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 46).take 5 = ["ששים", "עיר", "כל", "חבל", "ארגוב"] ∧
     (words.drop 99).take 5 = ["קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא"]) ∧
    (holyNow true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FirstSanctityLasting
