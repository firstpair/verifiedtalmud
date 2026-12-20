import VerifiedTalmud.Catalog
import VerifiedTalmud.TheTwoMentionsOfSolomonAndAla
/-! 18a:5, 18a:13. Assume Rava’s stricter premises that erasure must be separate and each must receive her own water. Parameterize both answers to the final unresolved question. Compare Rav Ashi’s two-part formula and the double response with the weaker implication studied in Shevuot. The further distinctions about the man and marital status do not collapse the two clauses. -/
namespace Talmud.DividingTheWaterAndTheTwoResponses
open Catalog

def paragraph5 : List String := ["ואם", "תמצא", "לומר", "הא", "לאו", "דידה", "קא", "שתיא", "והא", "לאו", "דידה", "קא", "שתיא", "חזר", "וחלקן", "מהו", "יש", "ברירה", "או", "אין", "ברירה", "תיקו"]
def paragraph13 : List String := ["מתני׳", "על", "מה", "היא", "אומרת", "אמן", "אמן", "אמן", "על", "האלה", "אמן", "על", "השבועה", "אמן", "מאיש", "זה", "אמן", "מאיש", "אחר", "אמן", "שלא", "שטיתי", "ארוסה", "ונשואה"]
def context18ap3 : List String := ["בעי", "רבא", "כתב", "ב'", "מגילות", "לשתי", "סוטות", "ומחקן", "לתוך", "כוס", "אחד", "מהו", "כתיבה", "לשמה", "בעינן", "והאיכא", "או", "דילמא", "בעינן", "נמי", "מחיקה", "לשמה"]
def context18ap4 : List String := ["ואם", "תמצא", "לומר", "בעינן", "נמי", "מחיקה", "לשמה", "מחקן", "בב'", "כוסות", "וחזר", "ועירבן", "מהו", "מחיקה", "לשמה", "בעינן", "והאיכא", "או", "דילמא", "הא", "לאו", "דידה", "קא", "שתיא", "והא", "לאו", "דידה", "קא", "שתיא"]
def context18ap12 : List String := ["אמר", "רב", "אשי", "אלה", "איכא", "שבועה", "ליכא", "אלא", "אמר", "רב", "אשי", "משביעני", "עליך", "שלא", "נטמאת", "ואם", "נטמאת", "יבואו", "ביך"]
def context18bp1 : List String := ["ושומרת", "יבם", "וכנוסה", "אמן", "שלא", "נטמאתי", "ואם", "נטמאתי", "יבואו", "בי"]
def words : List String := paragraph5 ++ paragraph13

open TheTwoMentionsOfSolomonAndAla
def allocated (separate mixed divided clarify : Bool) :=
  separate && (!mixed || (divided && clarify))

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context18ap3.drop 0).take 2 = ["בעי", "רבא"]) else
  if p = «rav-ashi» then decide ((context18ap12.drop 7).take 4 = ["אלא", "אמר", "רב", "אשי"]) else
  false

theorem conditionalDilemma (s m d : Bool) :
    (inPassage «rava» = true ∧
     (context18ap4.drop 10).take 3 = ["וחזר", "ועירבן", "מהו"] ∧
     (words.drop 13).take 9 = ["חזר", "וחלקן", "מהו", "יש", "ברירה", "או", "אין", "ברירה", "תיקו"]) ∧
    (allocated s m d true ≠ allocated s m d false ↔ s = true ∧ m = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> cases d <;> decide

theorem doubleAssent (c o : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context18bp1.drop 0).take 3 = ["ושומרת", "יבם", "וכנוסה"] ∧
     (context18bp1.drop 3).take 7 = ["אמן", "שלא", "נטמאתי", "ואם", "נטמאתי", "יבואו", "בי"] ∧
     (words.drop 29).take 6 = ["אמן", "על", "האלה", "אמן", "על", "השבועה"] ∧
     (words.drop 35).take 6 = ["אמן", "מאיש", "זה", "אמן", "מאיש", "אחר"]) ∧
    (accompanied c o ≠ (c && o) ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

end Talmud.DividingTheWaterAndTheTwoResponses
