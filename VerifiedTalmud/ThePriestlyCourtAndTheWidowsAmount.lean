import VerifiedTalmud.Catalog
/-! 12a:14, 12a:15. One maneh represents one hundred zuz. Keep the four hundred for the priestly court’s virgin case fixed. At the original widow rate, the two widows receive equal amounts, each one quarter of that sum. Rav Ashi supplies successive enactments. During the intermediate increase the gap from four hundred narrows by one hundred, and after restoration the original gap returns. -/
namespace Talmud.ThePriestlyCourtAndTheWidowsAmount
open Catalog

def paragraph14 : List String := ["מתני׳", "אחת", "אלמנת", "ישראל", "ואחת", "אלמנת", "כהנים", "כתובתה", "מנה", "בית", "דין", "של", "כהנים", "היו", "גובין", "לבתולה", "ארבע", "מאות", "זוז", "ולא", "מיחו", "בידם", "חכמים:"]
def paragraph15 : List String := ["גמ׳", "תנא", "ואלמנת", "כהנים", "כתובתה", "מאתים", "והאנן", "תנן", "אחת", "אלמנת", "ישראל", "ואחת", "אלמנת", "כהנים", "כתובתן", "מנה"]
def context12ap16 : List String := ["אמר", "רב", "אשי", "שתי", "תקנות", "הוו", "מעיקרא", "תקינו", "לבתולה", "ארבע", "מאות", "זוז", "ולאלמנה", "מנה"]
def context12bp1 : List String := ["כיון", "דחזו", "דמזלזלי", "בהו", "תקינו", "להו", "מאתן", "כיון", "דחזו", "דקא", "פרשין", "מינייהו", "דאמרי", "עד", "דנסבינן", "אלמנת", "כהנים", "ניזיל", "ניסיב", "בתולה", "בת", "ישראל", "אהדרינהו", "למלתייהו:"]
def words : List String := paragraph14 ++ paragraph15

def widow (priestly raised : Bool) : Nat := if priestly && raised then 200 else 100
def difference (raised : Bool) := 400 - widow true raised

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context12ap16.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem usual (p : Bool) :
    ((context12ap16.drop 6).take 8 = ["מעיקרא", "תקינו", "לבתולה", "ארבע", "מאות", "זוז", "ולאלמנה", "מנה"] ∧
     (words.drop 1).take 8 = ["אחת", "אלמנת", "ישראל", "ואחת", "אלמנת", "כהנים", "כתובתה", "מנה"] ∧
     (words.drop 13).take 6 = ["היו", "גובין", "לבתולה", "ארבע", "מאות", "זוז"]) ∧
    (widow p false = widow false false ∧ 4 * widow p false = 400) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem temporary (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context12bp1.drop 4).take 3 = ["תקינו", "להו", "מאתן"] ∧
     (context12bp1.drop 22).take 2 = ["אהדרינהו", "למלתייהו:"] ∧
     (words.drop 25).take 4 = ["ואלמנת", "כהנים", "כתובתה", "מאתים"] ∧
     (words.drop 29).take 10 = ["והאנן", "תנן", "אחת", "אלמנת", "ישראל", "ואחת", "אלמנת", "כהנים", "כתובתן", "מנה"]) ∧
    (difference r + (if r then 100 else 0) = 300 ∧ (widow true r ≠ widow false r ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThePriestlyCourtAndTheWidowsAmount
