import VerifiedTalmud.Catalog
/-! 13a:7–8. Consider Rabbi Yehuda’s proposal under the one-household requirement. A living second wife then remains married. Exactly when both live the resulting count is two. A surviving second wife is now divorced. Assuming at least one survivor, the arrangement fails precisely when the original wife alone dies. -/
namespace Talmud.TwoFailedConditionsForTheSecondHousehold
open Catalog

def paragraph7 : List String := ["דהדר", "מגרש", "לה", "אי", "מגרש", "לה", "הדרא", "קושיין", "לדוכתא", "לא", "צריכא", "דמגרש", "לה", "על", "תנאי", "דאמר", "לה", "הרי", "זה", "גיטיך", "על", "מנת", "[שתמותי", "ודילמא", "לא", "מייתא", "והוה", "ליה", "שני", "בתים"]
def paragraph8 : List String := ["אלא", "דאמר", "לה", "הרי", "זה", "גיטיך", "על", "מנת", "שלא", "תמותי", "אי", "לא", "מיתה", "מיגרשא", "לה", "ואי", "מיתה", "הא", "קיימא", "הך", "ודילמא", "היא", "לא", "מיתה", "והוה", "ליה", "גיטא", "דהאי", "גיטא", "ומייתא", "חברתה", "וקם", "ליה", "בלא", "בית"]

def words : List String := paragraph7 ++ paragraph8
def context13ap4 : List String := ["אמרו", "לו", "א\"כ", "אין", "לדבר", "סוף", "שפיר", "קא", "אמרי", "ליה", "לרבי", "יהודה", "ורבי", "יהודה", "אמר", "לך", "למיתה", "דחדא", "חיישינן", "למיתה", "דתרתי", "לא", "חיישינן", "ורבנן", "אי", "איכא", "למיחש", "אפילו", "למיתה", "דתרין", "חיישינן"]
def context13ap6 : List String := ["ומי", "סגי", "ליה", "בתקנתא", "ביתו", "אמר", "רחמנא", "והך", "לאו", "ביתו", "היא", "דמקדש", "לה", "והא", "כמה", "דלא", "כניס", "לה", "לאו", "ביתו", "היא", "דכניס", "לה", "א\"כ", "הוה", "ליה", "שני", "בתים", "ורחמנא", "אמר", "(ויקרא", "טז,", "ו)", "וכפר", "בעדו", "ובעד", "ביתו", "ולא", "בעד", "שני", "בתים"]
def homes (divorceOnDeath originalLives secondLives : Bool) : Nat :=
  (if originalLives then 1 else 0) +
  (if secondLives && divorceOnDeath then 1 else 0)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context13ap4.drop 12).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["דמגרש", "לה", "על", "תנאי"] ∧
     (words.drop 20).take 10 = ["על", "מנת", "[שתמותי", "ודילמא", "לא", "מייתא", "והוה", "ליה", "שני", "בתים"]) ∧
    (((context13ap4.drop 16).take 7 = ["למיתה", "דחדא", "חיישינן", "למיתה", "דתרתי", "לא", "חיישינן"] ∧ (context13ap6.drop 33).take 8 = ["וכפר", "בעדו", "ובעד", "ביתו", "ולא", "בעד", "שני", "בתים"]) ∧ (homes true a b = 2 ↔ a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 4 = ["על", "מנת", "שלא", "תמותי"] ∧
     (words.drop 40).take 10 = ["אי", "לא", "מיתה", "מיגרשא", "לה", "ואי", "מיתה", "הא", "קיימא", "הך"] ∧
     (words.drop 59).take 6 = ["ומייתא", "חברתה", "וקם", "ליה", "בלא", "בית"]) ∧
    (((context13ap4.drop 16).take 7 = ["למיתה", "דחדא", "חיישינן", "למיתה", "דתרתי", "לא", "חיישינן"] ∧ (context13ap6.drop 33).take 8 = ["וכפר", "בעדו", "ובעד", "ביתו", "ולא", "בעד", "שני", "בתים"]) ∧ ((a = true ∨ b = true) → (homes false a b ≠ 1 ↔ a = false ∧ b = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoFailedConditionsForTheSecondHousehold
