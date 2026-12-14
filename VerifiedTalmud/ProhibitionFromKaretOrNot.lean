import VerifiedTalmud.Catalog
/-! 4a:21–24. The first flag says the source verse is one of karet, the second that the ruling follows Rabbi Yishmael. Rabbi Yishmael learns a prohibition from a prohibition and also from karet, so the fat of a wild animal is excluded. The Rabbis learn a prohibition only from another prohibition, not from karet. Only karet under the Rabbis’ view blocks the derivation. -/
namespace Talmud.ProhibitionFromKaretOrNot
open Catalog

def paragraph21 : List String := ["מכלל", "דרבנן", "סברי", "לא", "ילפינן", "דבר", "למד", "מעניינו", "לא", "דכולי", "עלמא", "ילפינן", "דבר", "הלמד", "מעניינו", "והכא", "בהא", "פליגי", "רבי", "ישמעאל", "סבר", "למידין", "לאו", "מלאו", "בין", "מלאו", "ובין", "מלאו", "דכרת"]
def paragraph22 : List String := ["דכל", "חלב", "שור", "וכשב", "ועז", "מלאו", "(ויקרא", "ג,", "יז)", "דחוקת", "עולם", "לדורותיכם", "בכל", "מושבותיכם", "כל", "חלב", "וכל", "דם", "לא", "תאכלו", "דכתיב", "בעניינא", "דקדשים", "ובקדשים", "לא", "אית", "בהון", "חיה", "אף", "כל", "חלב", "שור", "כי", "כתיב", "ליה", "סתמא", "ליכא", "לספוקי", "בחיה", "הלכך", "שור", "וכשב", "ועז", "לחלק", "הוא", "דאתא", "לחייב", "על", "כל", "אחת", "ואחת"]
def paragraph23 : List String := ["וילפינן", "לאו", "דכל", "חלב", "ולאו", "דחוקת", "עולם", "מכרת", "(ויקרא", "ז,", "כה)", "דכי", "כל", "אוכל", "חלב", "מן", "הבהמה", "אשר", "יקריבו", "ממנה", "מה", "ההוא", "לחלק", "אף", "הדין", "לחלק"]
def paragraph24 : List String := ["ורבנן", "לאו", "מלאו", "ילפינן", "לאו", "מכרת", "לא", "ילפינן"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev derivesProhibition (fromKaret yishmaelView : Bool) : Bool := !fromKaret || yishmaelView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 18).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 18).take 11 = ["רבי", "ישמעאל", "סבר", "למידין", "לאו", "מלאו", "בין", "מלאו", "ובין", "מלאו", "דכרת"]) ∧
    (derivesProhibition true true = true ∧ derivesProhibition false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 106).take 8 = ["ורבנן", "לאו", "מלאו", "ילפינן", "לאו", "מכרת", "לא", "ילפינן"]) ∧
    (derivesProhibition a b = false ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ProhibitionFromKaretOrNot
