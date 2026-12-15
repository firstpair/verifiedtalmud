import VerifiedTalmud.Catalog
/-! 119b:17–20. Restrict to animal sacrifices, meal offerings and birds. The category concerns the verse’s scope. Track priest, vestments and service vessels respectively within this teaching. -/
namespace Talmud.SlaughteredOfferingsAndThePublicAltar
open Catalog

def paragraph17 : List String := ["(ויקרא", "יז,", "ה)", "זבחים", "ולא", "מנחות", "זבחים", "ולא", "עופות"]
def paragraph18 : List String := ["וכהן", "דכתיב", "(ויקרא", "יז,", "ו)", "וזרק", "הכהן", "בגדי", "שרת", "(שמות", "כח,", "מג)", "לשרת", "בקדש"]
def paragraph19 : List String := ["וכלי", "שרת", "(במדבר", "ד,", "יב)", "אשר", "ישרתו", "בם", "בקודש:", "לריח", "ניחוח", "דכתיב", "(ויקרא", "א,", "ט)", "לריח", "ניחוח", "לה':"]
def paragraph20 : List String := ["מחיצה", "בדמים", "דכתיב", "(שמות", "כז,", "ה)", "והיתה", "הרשת", "עד", "חצי", "המזבח:", "ריחוץ", "ידים", "דכתיב", "(שמות", "מ,", "לב)", "ובקרבתם", "אל", "המזבח", "ירחצו"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev inCategory (meal bird : Bool) := !(meal || bird)
abbrev requirements (publicAltar : Bool) := (publicAltar,publicAltar,publicAltar)

theorem textualCase (b : Bool) :
    ((words.drop 3).take 6 = ["זבחים", "ולא", "מנחות", "זבחים", "ולא", "עופות"]) ∧
    (inCategory true b = false ∧ inCategory b true = false ∧ inCategory false false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 14).take 2 = ["וזרק", "הכהן"] ∧
     (words.drop 16).take 2 = ["בגדי", "שרת"] ∧
     (words.drop 23).take 2 = ["וכלי", "שרת"]) ∧
    (requirements true = (true,true,true) ∧ requirements false = (false,false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughteredOfferingsAndThePublicAltar
