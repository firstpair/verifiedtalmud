import VerifiedTalmud.Catalog
/-! 47a:13, 47a:14, 47a:15. Treat acknowledgment of hardship and the stated expression of humility as a sufficient response to proceed to instruction in this reported sequence. Keep this distinct from completing conversion. Model some as at least one example, with the two classes counted separately. The gifts to the poor and the listed penalties supply content, without defining an exhaustive syllabus. Require mention of reward alongside consequences while respecting the continuation’s limit on overwhelming the candidate. The model imposes no fixed number of additional details. -/
namespace Talmud.TheScopeOfTheInstructionToAConvert
open Catalog

def paragraph13 : List String := ["תנו", "רבנן", "גר", "שבא", "להתגייר", "בזמן", "הזה", "אומרים", "לו", "מה", "ראית", "שבאת", "להתגייר", "אי", "אתה", "יודע", "שישראל", "בזמן", "הזה", "דוויים", "דחופים", "סחופים", "ומטורפין", "ויסורין", "באין", "עליהם", "אם", "אומר", "יודע", "אני", "ואיני", "כדאי", "מקבלין", "אותו", "מיד"]
def paragraph14 : List String := ["ומודיעין", "אותו", "מקצת", "מצות", "קלות", "ומקצת", "מצות", "חמורות", "ומודיעין", "אותו", "עון", "לקט", "שכחה", "ופאה", "ומעשר", "עני", "ומודיעין", "אותו", "ענשן", "של", "מצות", "אומרים", "לו", "הוי", "יודע", "שעד", "שלא", "באת", "למדה", "זו", "אכלת", "חלב", "אי", "אתה", "ענוש", "כרת", "חללת", "שבת", "אי", "אתה", "ענוש", "סקילה", "ועכשיו", "אכלת", "חלב", "ענוש", "כרת", "חללת", "שבת", "ענוש", "סקילה"]
def paragraph15 : List String := ["וכשם", "שמודיעין", "אותו", "ענשן", "של", "מצות", "כך", "מודיעין", "אותו", "מתן", "שכרן", "אומרים", "לו", "הוי", "יודע", "שהעולם", "הבא", "אינו", "עשוי", "אלא", "לצדיקים", "וישראל", "בזמן", "הזה", "אינם", "יכולים", "לקבל"]
def context47bp1 : List String := ["לא", "רוב", "טובה", "ולא", "רוב", "פורענות", "ואין", "מרבין", "עליו", "ואין", "מדקדקין", "עליו"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph15

def informed (light severe : Nat) := decide (0 < light ∧ 0 < severe)

theorem initialReception (aware humble : Bool) :
    ((words.drop 26).take 9 = ["אם", "אומר", "יודע", "אני", "ואיני", "כדאי", "מקבלין", "אותו", "מיד"]) ∧
    ((aware && humble) ≠ aware ↔ aware = true ∧ humble = false) := by
  refine ⟨by decide, ?_⟩
  cases aware <;> cases humble <;> decide

theorem bothKinds (light severe : Nat) :
    ((words.drop 37).take 6 = ["מקצת", "מצות", "קלות", "ומקצת", "מצות", "חמורות"]) ∧
    (informed light severe = true → 2 ≤ light + severe) := by
  refine ⟨by decide, ?_⟩
  simp [informed] <;> omega

theorem balancedNotice (penalty reward overload : Bool) :
    ((context47bp1.drop 0).take 6 = ["לא", "רוב", "טובה", "ולא", "רוב", "פורענות"] ∧
     (context47bp1.drop 6).take 6 = ["ואין", "מרבין", "עליו", "ואין", "מדקדקין", "עליו"] ∧
     (words.drop 86).take 11 = ["וכשם", "שמודיעין", "אותו", "ענשן", "של", "מצות", "כך", "מודיעין", "אותו", "מתן", "שכרן"]) ∧
    ((penalty && reward && !overload) ≠ penalty ↔ penalty = true ∧ (reward = false ∨ overload = true)) := by
  refine ⟨by decide, ?_⟩
  cases penalty <;> cases reward <;> cases overload <;> decide

end Talmud.TheScopeOfTheInstructionToAConvert
