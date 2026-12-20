import VerifiedTalmud.Catalog
/-! 71a:13–14, 71a:15, 71a:16–17, 71a:18. In the specific case of communication by gesture from the outset, the reply accepts symmetry for his own marriage. The alternative case introduces an inherited bond whose origin may differ. Use the legal categories in the source and keep the later proposed precaution off. The deciding factor is a bond inherited from a brother whose marriage had the stronger standing in this discussion. The second account extends the restriction between two similar levirate cases and leaves a direct marriage alone. Exactly one case changes from the first account. The next mishna distinguishes sisters from unrelated wives and allows subsequent release for the latter. In the compared levirate case with the weaker initial bond, that permission excludes the extended precaution and supports the first reply. -/
namespace Talmud.TwoOriginsOfTheLevirateBond
open Catalog

def paragraph13 : List String := ["וחרש", "מעיקרו", "לא", "כשם", "שכונסה", "ברמיזה", "כך", "מוציאה", "ברמיזה"]
def paragraph14 : List String := ["אי", "באשתו", "ה\"נ", "הכא", "במאי", "עסקינן", "ביבמתו"]
def paragraph15 : List String := ["יבמתו", "ממאן", "אילימא", "דנפלה", "ליה", "מאחיו", "חרש", "כשם", "שכניסתה", "ברמיזה", "כך", "יציאתה", "ברמיזה", "אלא", "דנפלה", "ליה", "מאחיו", "פיקח"]
def paragraph16 : List String := ["ואיבעית", "אימא", "לעולם", "דנפלה", "ליה", "מאחיו", "חרש", "וגזירה", "אחיו", "חרש", "אטו", "אחיו", "פיקח"]
def paragraph17 : List String := ["אי", "הכי", "אשתו", "נמי", "יבמתו", "ביבמתו", "מיחלפא", "אשתו", "ביבמתו", "לא", "מיחלפא"]
def paragraph18 : List String := ["ומי", "גזרינן", "חרש", "אטו", "פיקח"]
def context71ap12 : List String := ["תנאי", "היא", "דתניא", "אמר", "רבן", "שמעון", "בן", "גמליאל", "במה", "דברים", "אמורים", "בחרש", "מעיקרו", "אבל", "פיקח", "ונתחרש", "הוא", "כותב", "והן", "חותמין"]
def context71bp1 : List String := ["והתנן", "שני", "אחין", "חרשין", "נשואין", "שתי", "אחיות", "פיקחות", "או", "שתי", "אחיות", "חרשות", "או", "שתי", "אחיות", "אחת", "פיקחת", "ואחת", "חרשת", "וכן", "שתי", "אחיות", "חרשות", "נשואות", "לשני", "אחין", "פיקחין", "או", "לשני", "אחין", "חרשין", "או", "לשני", "אחין", "אחד", "פיקח", "ואחד", "חרש", "הרי", "אלו", "פטורות", "מן", "החליצה", "ומן", "היבום"]
def context71bp2 : List String := ["ואם", "היו", "נכריות", "יכנסו", "ואם", "רצו", "להוציאן", "יוציאו"]
def context71bp3 : List String := ["אלא", "מחוורתא", "כדשנין", "מעיקרא"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18

def byGesture (levirate brotherStronger decree : Bool) :=
  !levirate || !(brotherStronger || decree)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context71ap12.drop 3).take 5 = ["אמר", "רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem ownMarriage (b d : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 6 = ["כשם", "שכונסה", "ברמיזה", "כך", "מוציאה", "ברמיזה"] ∧
     (words.drop 9).take 7 = ["אי", "באשתו", "ה\"נ", "הכא", "במאי", "עסקינן", "ביבמתו"]) ∧
    (byGesture false b d = true ∧ (byGesture true b d = false ↔ b = true ∨ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem origin (l b : Bool) :
    ((words.drop 19).take 4 = ["דנפלה", "ליה", "מאחיו", "חרש"] ∧
     (words.drop 29).take 5 = ["אלא", "דנפלה", "ליה", "מאחיו", "פיקח"]) ∧
    ((byGesture l b false = false ↔ l = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

theorem scope (l b : Bool) :
    ((words.drop 41).take 6 = ["וגזירה", "אחיו", "חרש", "אטו", "אחיו", "פיקח"] ∧
     (words.drop 51).take 7 = ["יבמתו", "ביבמתו", "מיחלפא", "אשתו", "ביבמתו", "לא", "מיחלפא"]) ∧
    (byGesture l b true ≠ byGesture l b false ↔ l = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

theorem test (d : Bool) :
    ((context71bp1.drop 1).take 6 = ["שני", "אחין", "חרשין", "נשואין", "שתי", "אחיות"] ∧
     (context71bp2.drop 0).take 8 = ["ואם", "היו", "נכריות", "יכנסו", "ואם", "רצו", "להוציאן", "יוציאו"] ∧
     (context71bp3.drop 1).take 3 = ["מחוורתא", "כדשנין", "מעיקרא"] ∧
     (words.drop 58).take 5 = ["ומי", "גזרינן", "חרש", "אטו", "פיקח"]) ∧
    (byGesture true false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoOriginsOfTheLevirateBond
