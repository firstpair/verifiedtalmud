import VerifiedTalmud.Catalog
/-! 16a:6–7. Rabbi Elazar reports to Rabbi Ami and Rabbi Asi the exception taught by Rabbi Yoḥanan. In the uncertainty between the repeated clauses of Shema, beginning the later continuation removes the instruction to go back. The next Mishnah gives a separate rule for a tree or building course. The permission for Shema does not extend to the standing prayer. -/
namespace Talmud.ShemaReportAndWorkerRule
open Catalog

def paragraph6 : List String := ["אתא", "ואמר", "להו", "אמרו", "ליה", "אלו", "לא", "באנו", "אלא", "לשמוע", "דבר", "זה", "דיינו:"]
def paragraph7 : List String := ["מתני׳", "האומנין", "קורין", "בראש", "האילן", "ובראש", "הנדבך", "מה", "שאינן", "רשאין", "לעשות", "כן", "בתפלה"]

def words : List String := paragraph6 ++ paragraph7
def context16ap3 : List String := ["רבי", "אמי", "ורבי", "אסי", "הוו", "קא", "קטרין", "ליה", "גננא", "לר'", "אלעזר", "אמר", "להו", "אדהכי", "והכי", "איזיל", "ואשמע", "מלתא", "דבי", "מדרשא", "ואיתי", "ואימא", "לכו", "אזל", "אשכחיה", "לתנא", "דקתני", "קמיה", "דר'", "יוחנן"]
def context16ap5 : List String := ["אמר", "ליה", "ר'", "יוחנן", "לא", "שנו", "אלא", "שלא", "פתח", "בלמען", "ירבו", "ימיכם", "אבל", "פתח", "בלמען", "ירבו", "ימיכם", "סרכיה", "נקט", "ואתי"]
def returnToFirst (beganContinuation : Bool) := !beganContinuation
def mayStayAbove (worker prayer : Bool) := worker && !prayer
def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((context16ap3.drop 0).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((context16ap3.drop 2).take 2 = ["ורבי", "אסי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context16ap3.drop 9).take 2 = ["לר'", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context16ap5.drop 2).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (began : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 13 = ["אתא", "ואמר", "להו", "אמרו", "ליה", "אלו", "לא", "באנו", "אלא", "לשמוע", "דבר", "זה", "דיינו:"]) ∧
    (((context16ap5.drop 12).take 8 = ["אבל", "פתח", "בלמען", "ירבו", "ימיכם", "סרכיה", "נקט", "ואתי"]) ∧ (returnToFirst began = false ↔ began = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases began <;> decide

theorem consequence (prayer : Bool) :
    ((words.drop 14).take 6 = ["האומנין", "קורין", "בראש", "האילן", "ובראש", "הנדבך"] ∧
     (words.drop 20).take 6 = ["מה", "שאינן", "רשאין", "לעשות", "כן", "בתפלה"]) ∧
    (((context16ap5.drop 12).take 8 = ["אבל", "פתח", "בלמען", "ירבו", "ימיכם", "סרכיה", "נקט", "ואתי"]) ∧ (mayStayAbove true prayer = true ↔ prayer = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases prayer <;> decide

end Talmud.ShemaReportAndWorkerRule
