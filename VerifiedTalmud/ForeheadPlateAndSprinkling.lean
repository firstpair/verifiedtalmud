import VerifiedTalmud.Catalog
import VerifiedTalmud.OutsideDonorsAndImpurity
/-! 25a:1, 25a:2–3, 25a:11. Assume the handful was offered. Isolate impurity from departure outside the permitted area. The frontplate answers the former alone. Among the candidates drop improper intent and leftovers under the express exclusions. Impurity remains, with a precedent for communal permission. Complete the non-Israelite case over the page. Compare the presented distinctions by donor, communal status and intention with Zevachim 45a–b, before any later reinterpretation. -/
namespace Talmud.ForeheadPlateAndSprinkling
open Catalog

def paragraph1 : List String := ["מתני׳", "נטמא", "הקומץ", "והקריבו", "הציץ", "מרצה", "יצא", "והקריבו", "אין", "הציץ", "מרצה", "שהציץ", "מרצה", "על", "הטמא", "ואינו", "מרצה", "על", "היוצא:"]
def paragraph2 : List String := ["גמ׳", "תנו", "רבנן", "(שמות", "כח,", "לח)", "ונשא", "אהרן", "את", "עון", "הקדשים", "וכי", "איזה", "עון", "הוא", "נושא", "אם", "תאמר", "עון", "פיגול", "הרי", "כבר", "נאמר", "לא", "יחשב", "א\"ת", "עון", "נותר", "הרי", "כבר", "נאמר", "לא", "ירצה"]
def paragraph3 : List String := ["הא", "אינו", "נושא", "אלא", "עון", "טומאה", "שהותרה", "מכללה", "בציבור"]
def paragraph11 : List String := ["תנו", "רבנן", "דם", "שנטמא", "וזרקו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה", "במה", "דברים", "אמורים", "ביחיד", "אבל", "בציבור", "בין", "בשוגג", "בין", "במזיד", "הורצה", "ובעובד", "כוכבים", "בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph11
def context25bp1 : List String := ["לא", "הורצה"]
def covers (unclean outside : Bool) := unclean && !outside
def brought (israel community deliberate : Bool) := if israel then (community || !deliberate) else false

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 25).take 5 = ["ונשא", "אהרן", "את", "עון", "הקדשים"]) else
  false

theorem handful  :
    ((words.drop 11).take 8 = ["שהציץ", "מרצה", "על", "הטמא", "ואינו", "מרצה", "על", "היוצא:"]) ∧
    (covers true false = true ∧ covers false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem aaron  :
    (inPassage «aaron» = true ∧
     (words.drop 30).take 5 = ["וכי", "איזה", "עון", "הוא", "נושא"] ∧
     (words.drop 56).take 5 = ["עון", "טומאה", "שהותרה", "מכללה", "בציבור"]) ∧
    ([("piggul",false),("notar",false),("impurity",true)].filter Prod.snd = [("impurity",true)]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem bloodParallel (i c d : Bool) :
    ((words.drop 71).take 4 = ["במה", "דברים", "אמורים", "ביחיד"] ∧
     (words.drop 75).take 7 = ["אבל", "בציבור", "בין", "בשוגג", "בין", "במזיד", "הורצה"]) ∧
    (((context25bp1.drop 0).take 2 = ["לא", "הורצה"]) ∧ (brought i c d = Talmud.OutsideDonorsAndImpurity.accepted i c d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> cases d <;> decide

end Talmud.ForeheadPlateAndSprinkling
