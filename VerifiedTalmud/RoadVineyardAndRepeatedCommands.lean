import VerifiedTalmud.Catalog
/-! 31a:4, 31a:10–11, 31a:15–16, 31a:24. Before Abaye’s answer, negate the first exemption and restrict to the last liability example in turn. The resulting predictions conflict only for running on the road or grazing among vines. In Rava’s distinction set aside the land claim as in the question. Where notice precedes the threat, lack of notice removes immediate danger and a deliberately ignored notice is treated as knowing abandonment. Model only involuntary loss on this ground. Rava reads repetition into the first verb itself. The second also includes taking the young for a mitzva. Compare the limited proposal with the answer for any recurrence beyond the second. After Rabbi Shimon’s treatment of the two assistance verses, the text contrasts animal suffering and the owner’s absence. Either could be a reason unavailable in the other case. This comparison concerns the proposed explanations alone. -/
namespace Talmud.RoadVineyardAndRepeatedCommands
open Catalog

def paragraph4 : List String := ["מצא", "חמור", "ופרה", "[וכו']:", "הא", "גופה", "קשיא", "אמרת", "מצא", "חמור", "ופרה", "רועין", "בדרך", "אין", "זו", "אבידה", "רועין", "בדרך", "הוא", "דלא", "הוו", "אבידה", "הא", "רצה", "בדרך", "ורועה", "בין", "הכרמים", "הויא", "אבידה", "אימא", "סיפא", "חמור", "וכליו", "הפוכים", "ופרה", "רצה", "בין", "הכרמים", "הרי", "זו", "אבידה", "רצה", "בין", "הכרמים", "הוא", "דהויא", "אבידה", "הא", "רצה", "בדרך", "ורועה", "בין", "הכרמים", "אין", "זו", "אבידה"]
def paragraph10 : List String := ["ורועה", "בין", "הכרמים", "נהי", "דלא", "מסקבא", "תיפוק", "ליה", "משום", "אבידת", "קרקע", "בדכותי"]
def paragraph11 : List String := ["ותיפוק", "ליה", "משום", "אבידת", "גופה", "דדלמא", "קטלו", "לה", "באתרא", "דמתרו", "והדר", "קטלי", "ודלמא", "אתרו", "בה", "אי", "אתרו", "בה", "ולא", "אזדהרו", "בה", "ודאי", "אבידה", "מדעת", "היא:"]
def paragraph15 : List String := ["(דברים", "כב,", "ז)", "שלח", "תשלח", "אימא", "שלח", "חדא", "זימנא", "תשלח", "תרי", "זמני"]
def paragraph16 : List String := ["א\"ל", "שלח", "אפי'", "מאה", "פעמים", "משמע", "תשלח", "אין", "לי", "אלא", "לדבר", "הרשות", "לדבר", "מצוה", "מנין", "ת\"ל", "תשלח", "מ\"מ"]
def paragraph24 : List String := ["למה", "לי", "למכתב", "הני", "תרתי", "ולמה", "לי", "למכתב", "'", "אבידה", "צריכי", "דאי", "כתב", "רחמנא", "הני", "תרתי", "משום", "דצערא", "דמרה", "איתא", "צערא", "דידה", "איתא", "אבל", "אבידה", "דצערא", "דמרה", "איתא", "וצערא", "דידה", "ליתא", "אימא", "לא", "ואי", "אשמעינן", "אבידה", "משום", "דליתא", "למרה", "בהדה"]
def context31ap5 : List String := ["אמר", "אביי", "(איוב", "לו,", "לג)", "יגיד", "עליו", "ריעו", "תנא", "רועה", "בדרך", "דלא", "הויא", "אבידה", "והוא", "הדין", "לרועה", "בין", "הכרמים", "תנא", "רצה", "בין", "הכרמים", "דהויא", "אבידה", "והוא", "הדין", "לרצה", "בדרך"]
def context31ap12 : List String := ["החזירה", "וברחה", "החזירה", "וברחה", "[וכו']:", "א\"ל", "ההוא", "מדרבנן", "לרבא", "אימא", "השב", "חדא", "זמנא", "תשיבם", "תרי", "זמני"]
def context31ap23 : List String := ["ולר\"ש", "דאמר", "אף", "טעינה", "בחנם", "מאי", "איכא", "למימר", "לר\"ש", "לא", "מסיימי", "קראי"]
def context31ap8 : List String := ["רועה", "ארועה", "נמי", "לא", "קשיא", "כאן", "באבידת", "גופה", "כאן", "באבידת", "קרקע"]
def context31bp1 : List String := ["אבל", "הני", "תרתי", "דאיתא", "למרה", "בהדה", "אימא", "לא", "צריכא"]
def words : List String := paragraph4 ++ paragraph10 ++ paragraph11 ++ paragraph15 ++ paragraph16 ++ paragraph24

def initial (runs vineyard : Bool) := runs || vineyard
def finalCase (runs vineyard : Bool) := runs && vineyard
def warningRisk (warned ownerIgnored : Bool) := warned && !ownerIgnored
def sendAway (limited sacred : Bool) (iteration : Nat) :=
  0 < iteration ∧ (limited = false ∨ (iteration ≤ 2 ∧ sacred = false))
def rationale (animalPain ownerAbsent : Bool) := animalPain || ownerAbsent

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context31ap5.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context31ap12.drop 8).take 1 = ["לרבא"]) else
  if p = «shimon-bar-yochai» then decide ((context31ap23.drop 0).take 1 = ["ולר\"ש"]) else
  false

theorem mixedCases (runs vineyard : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 5 = ["רועין", "בדרך", "אין", "זו", "אבידה"] ∧
     (words.drop 42).take 6 = ["רצה", "בין", "הכרמים", "הוא", "דהויא", "אבידה"]) ∧
    (initial runs vineyard ≠ finalCase runs vineyard ↔ runs ≠ vineyard) := by
  refine ⟨by decide, ?_⟩
  cases runs <;> cases vineyard <;> decide

theorem warning (ignored : Bool) :
    (inPassage «rava» = true ∧
     (context31ap8.drop 5).take 6 = ["כאן", "באבידת", "גופה", "כאן", "באבידת", "קרקע"] ∧
     (words.drop 60).take 9 = ["נהי", "דלא", "מסקבא", "תיפוק", "ליה", "משום", "אבידת", "קרקע", "בדכותי"] ∧
     (words.drop 84).take 10 = ["אי", "אתרו", "בה", "ולא", "אזדהרו", "בה", "ודאי", "אבידה", "מדעת", "היא:"]) ∧
    (warningRisk false ignored = false ∧ warningRisk true true = false ∧ (warningRisk true ignored = true ↔ ignored = false)) := by
  refine ⟨by decide, ?_⟩
  cases ignored <;> decide

theorem dispatch (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 100).take 6 = ["שלח", "חדא", "זימנא", "תשלח", "תרי", "זמני"] ∧
     (words.drop 118).take 6 = ["לדבר", "מצוה", "מנין", "ת\"ל", "תשלח", "מ\"מ"]) ∧
    (2 < n → ¬ sendAway true false n ∧ sendAway false false n ∧ sendAway false true n) := by
  refine ⟨by decide, ?_⟩
  simp [sendAway] <;> omega

theorem bothNeeded (pain absent : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context31bp1.drop 0).take 9 = ["אבל", "הני", "תרתי", "דאיתא", "למרה", "בהדה", "אימא", "לא", "צריכא"] ∧
     (words.drop 140).take 7 = ["משום", "דצערא", "דמרה", "איתא", "צערא", "דידה", "איתא"] ∧
     (words.drop 157).take 7 = ["ואי", "אשמעינן", "אבידה", "משום", "דליתא", "למרה", "בהדה"]) ∧
    (rationale true false = true ∧ rationale false true = true ∧ (rationale pain absent = false ↔ pain = false ∧ absent = false)) := by
  refine ⟨by decide, ?_⟩
  cases pain <;> cases absent <;> decide

end Talmud.RoadVineyardAndRepeatedCommands
