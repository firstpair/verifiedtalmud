import VerifiedTalmud.Catalog
/-! 15a:1–2. Rav Yehuda in Rav’s name worries about a condition left for tomorrow. Rav Naḥman permits present sleep. When only the actual prohibition is postponed, the reply assumes the person will guard against violating it. Under the stated distinction an oath can concern an intangible activity. Restating the vow with a bodily object supplies the tangible subject. This tests the reformulation before the ensuing objections. -/
namespace Talmud.VowAndTheObjectOfSleep
open Catalog

def paragraph1 : List String := ["כי", "לא", "מזדהיר", "בתנאה", "אבל", "באיסוריה", "מזדהר"]
def paragraph2 : List String := ["תנן", "קונם", "שאני", "ישן", "שאני", "מהלך", "שאני", "מדבר", "וכו'", "היכי", "דמי", "אילימא", "כדקתני", "שאני", "ישן", "מי", "הוי", "נדרא", "והתנן", "חומר", "בשבועות", "שהשבועות", "חלות", "על", "דבר", "שיש", "בו", "ממש", "ועל", "דבר", "שאין", "בו", "ממש", "מה", "שאין", "כן", "בנדרים", "ושינה", "דבר", "שאין", "בו", "ממש", "הוא", "אלא", "דאמר", "קונם", "עיני", "בשינה"]

def words : List String := paragraph1 ++ paragraph2
def context14bp7 : List String := ["גמ׳", "איתמר", "קונם", "עיני", "בשינה", "היום", "אם", "אישן", "למחר", "אמר", "רב", "יהודה", "אמר", "רב", "אל", "יישן", "היום", "שמא", "יישן", "למחר", "ורב", "נחמן", "אמר", "יישן", "היום", "ולא", "חיישינן", "שמא", "יישן", "למחר", "ומודה", "רב", "יהודה", "באומר", "קונם", "עיני", "בשינה", "למחר", "אם", "אישן", "היום", "שישן", "היום"]
def maySleepToday (conditionLater cautious : Bool) := !(conditionLater && cautious)
def binding (oath tangible : Bool) := oath || tangible
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context14bp7.drop 9).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context14bp7.drop 12).take 5 = ["אמר", "רב", "אל", "יישן", "היום"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context14bp7.drop 20).take 2 = ["ורב", "נחמן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 7 = ["כי", "לא", "מזדהיר", "בתנאה", "אבל", "באיסוריה", "מזדהר"]) ∧
    (((context14bp7.drop 35).take 6 = ["עיני", "בשינה", "למחר", "אם", "אישן", "היום"]) ∧ (maySleepToday t true ≠ maySleepToday t false ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b : Bool) :
    ((words.drop 9).take 2 = ["שאני", "ישן"] ∧
     (words.drop 26).take 2 = ["חומר", "בשבועות"] ∧
     (words.drop 35).take 5 = ["ועל", "דבר", "שאין", "בו", "ממש"] ∧
     (words.drop 52).take 3 = ["קונם", "עיני", "בשינה"]) ∧
    (binding true b ≠ binding false b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.VowAndTheObjectOfSleep
