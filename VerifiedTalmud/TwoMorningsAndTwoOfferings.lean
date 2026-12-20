import VerifiedTalmud.Catalog
/-! 71b:1–2, 71b:3–4, 71b:5–6, 71b:14. Count the offering day from its morning and the endpoint as excluded. The two readings disagree on one whole day, the day after the offering. In the rejected split each of two consecutive offerings ends the very next morning. The second endpoint coincides with a two-day limit for the first offering, but the split itself leaves neither offering two days. Assign the complete qualified verse to the fourteenth and the vow passage to the fifteenth. For the fourteenth test the effect of the extra day phrase on the unqualified morning reading. For withdrawal, death or impurity learned only later, take authorization at slaughter as given. Compare the hidden defect with the preceding case of a blemish that should have been detected. -/
namespace Talmud.TwoMorningsAndTwoOfferings
open Catalog

def paragraph1 : List String := ["לימד", "על", "חגיגת", "י\"ד", "שנאכלת", "לשני", "ימים", "ולילה", "אחד", "או", "אינו", "אלא", "ליום", "ולילה", "כשהוא", "אומר", "(דברים", "טז,", "ד)", "ביום", "הראשון", "(לבקר)", "הרי", "בקר", "שני", "אמור"]
def paragraph2 : List String := ["או", "אינו", "אלא", "בקר", "ראשון", "ומה", "אני", "מקיים", "חגיגה", "הנאכלת", "לשני", "ימים", "ולילה", "אחד", "חוץ", "מזו", "כשהוא", "אומר", "בו", "(ויקרא", "ז,", "טז)", "אם", "נדר", "או", "נדבה", "לימד", "על", "חגיגת", "י\"ד", "שנאכלת", "לב'", "ימים", "ולילה", "א'"]
def paragraph3 : List String := ["אמר", "מר", "או", "אינו", "אלא", "בקר", "ראשון", "הא", "אמרת", "כשהוא", "אומר", "ביום", "הראשון", "(לבקר)", "הרי", "בקר", "שני", "אמור", "ה\"ק", "או", "אינו", "אלא", "בשתי", "חגיגו'", "הכתוב", "מדבר", "אחת", "חגיגת", "י\"ד", "ואחת", "חגיגת", "ט\"ו", "וזו", "לבוקרה", "וזו", "לבוקרה"]
def paragraph4 : List String := ["הדר", "אמר", "אלא", "דקי\"ל", "חגיגה", "הנאכלת", "לשני", "ימים", "ולילה", "אחד", "א\"כ", "אם", "נדר", "או", "נדבה", "במאי", "אי", "חגיגת", "י\"ד", "הא", "כתיב", "בה", "יום", "ולילה", "אי", "חגיגת", "ט\"ו", "הא", "כתיב", "בה", "יום", "ולילה"]
def paragraph5 : List String := ["אלא", "האי", "לחגיגת", "ט\"ו", "והאיך", "כוליה", "קרא", "לחגיגת", "י\"ד", "לימד", "על", "חגיגת", "י\"ד", "שנאכלת", "לשני", "ימים", "ולילה", "אחד"]
def paragraph6 : List String := ["טעמא", "דכתיב", "ביום", "הראשון", "לבקר", "דמאי", "בקר", "בקר", "שני", "הא", "כל", "היכא", "דכתיב", "בקר", "סתמא", "בקר", "ראשון", "ואע\"ג", "דלא", "כתב", "ביה", "ראשית:"]
def paragraph14 : List String := ["שחטו", "ונודע", "שמשכו", "הבעלים", "את", "ידם", "או", "שמתו", "או", "שנטמאו", "פטור", "מפני", "ששחט", "ברשות:", "גמ׳"]
def context71ap16 : List String := ["מאי", "היא", "דתניא", "(דברים", "טז,", "ד)", "לא", "ילין", "מן", "הבשר", "אשר", "תזבח", "בערב", "ביום", "הראשון", "לבקר"]
def context71bp13 : List String := ["שחטו", "ונמצא", "בעל", "מום", "חייב", "שחטו", "ונמצא", "טריפה", "בסתר", "פטור"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph14

def limit (startDay : Nat) (two : Bool) := startDay + if two then 2 else 1
def excuse (authorized detectable : Bool) := authorized && !detectable

theorem laterMorning (d n : Nat) :
    ((context71ap16.drop 13).take 3 = ["ביום", "הראשון", "לבקר"] ∧
     (words.drop 22).take 4 = ["הרי", "בקר", "שני", "אמור"] ∧
     (words.drop 52).take 9 = ["לימד", "על", "חגיגת", "י\"ד", "שנאכלת", "לב'", "ימים", "ולילה", "א'"]) ∧
    ((d ≤ n ∧ n < limit d true ∧ ¬ n < limit d false) ↔ n = d + 1) := by
  refine ⟨by decide, ?_⟩
  simp [limit] <;> omega

theorem twoSubjects (d : Nat) :
    ((words.drop 87).take 10 = ["אחת", "חגיגת", "י\"ד", "ואחת", "חגיגת", "ט\"ו", "וזו", "לבוקרה", "וזו", "לבוקרה"] ∧
     (words.drop 108).take 5 = ["אם", "נדר", "או", "נדבה", "במאי"]) ∧
    (limit d true = limit (d+1) false ∧ limit d false < limit d true ∧ limit (d+1) false < limit (d+1) true) := by
  refine ⟨by decide, ?_⟩
  simp [limit] <;> omega

theorem ordinaryMorning (qualified : Bool) :
    ((words.drop 133).take 5 = ["והאיך", "כוליה", "קרא", "לחגיגת", "י\"ד"] ∧
     (words.drop 156).take 8 = ["הא", "כל", "היכא", "דכתיב", "בקר", "סתמא", "בקר", "ראשון"]) ∧
    (limit 14 qualified = 16 ↔ qualified = true) := by
  refine ⟨by decide, ?_⟩
  cases qualified <;> decide

theorem permittedReliance (d : Bool) :
    ((context71bp13.drop 0).take 5 = ["שחטו", "ונמצא", "בעל", "מום", "חייב"] ∧
     (context71bp13.drop 5).take 5 = ["שחטו", "ונמצא", "טריפה", "בסתר", "פטור"] ∧
     (words.drop 171).take 12 = ["שמשכו", "הבעלים", "את", "ידם", "או", "שמתו", "או", "שנטמאו", "פטור", "מפני", "ששחט", "ברשות:"]) ∧
    (excuse true d ≠ excuse true false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoMorningsAndTwoOfferings
