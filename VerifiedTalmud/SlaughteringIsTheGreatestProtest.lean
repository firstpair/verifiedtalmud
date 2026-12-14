import VerifiedTalmud.Catalog
/-! 88a:11–14. The first flag marks a protest, the second that the master or husband slaughtered a lamb on the person’s behalf. The baraita excludes the wife because she can protest; one who protested is not included, and the second theorem supplies what counts as a protest. The first flag marks an explicit protest, the second slaughtering one’s own lamb. Rava says there is no greater protest than slaughtering one’s own. -/
namespace Talmud.SlaughteringIsTheGreatestProtest
open Catalog

def paragraph11 : List String := ["הא", "גופא", "קשיא", "אמרת", "חוץ", "מן", "האשה", "שיכולה", "למחות", "טעמא", "דמחי", "הא", "לא", "מחי", "נפקא", "בשל", "בעלה", "והא", "קתני", "רישא", "ולא", "על", "ידי", "אשתו", "אלא", "מדעתן", "הא", "סתמא", "לא", "נפקא"]
def paragraph12 : List String := ["מאי", "אלא", "מדעתן", "לאו", "דאמרי", "אין", "אלא", "בסתמא", "לאפוקי", "היכא", "דאמור", "לא"]
def paragraph13 : List String := ["והא", "כולם", "ששחטו", "ושחט", "רבן", "עליהן", "יוצאין", "בשל", "רבן", "דבסתמא", "וקתני", "חוץ", "מן", "האשה", "מפני", "שיכולה", "למחות"]
def paragraph14 : List String := ["אמר", "רבא", "כיון", "ששחטו", "אין", "לך", "מיחוי", "גדול", "מזה:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev includedWithMaster (protested masterSlaughtered : Bool) := masterSlaughtered && !protested
abbrev protestedBy (explicit slaughteredOwn : Bool) := explicit || slaughteredOwn

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 59).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["חוץ", "מן", "האשה", "שיכולה", "למחות"]) ∧
    (includedWithMaster (protestedBy false true) true = false ∧ includedWithMaster (protestedBy false false) true = true ∧ includedWithMaster p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 61).take 6 = ["כיון", "ששחטו", "אין", "לך", "מיחוי", "גדול"]) ∧
    (protestedBy false true = true ∧ protestedBy true s = true ∧ protestedBy false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SlaughteringIsTheGreatestProtest
