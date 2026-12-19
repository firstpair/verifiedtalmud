import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 88a:18. Assume the other requirements for a practical ruling. The first reading places the received tradition with the elder, the test case for Rabbi Elazar’s broader view. Under the reply the elder reasons independently and the court cites tradition. This is the unique orientation meeting Rav Kahana’s test. -/
namespace Talmud.ElderAndCourtSourcesReversed
open Catalog

def words : List String := ["תנן", "כך", "דרשתי", "וכך", "דרשו", "חבירי", "כך", "למדתי", "וכך", "למדו", "חבירי", "מאי", "לאו", "דהוא", "אמר", "מפי", "השמועה", "והם", "אומרין", "כך", "הוא", "בעינינו", "לא", "הוא", "אומר", "כך", "הוא", "בעיני", "והם", "אומרים", "מפי", "השמועה"]

def context88ap15 : List String := ["ג'", "בתי", "דינין", "וכו':", "אמר", "רב", "כהנא", "הוא", "אומר", "מפי", "השמועה", "והן", "אומרין", "מפי", "השמועה", "אינו", "נהרג"]
def context88ap17 : List String := ["ור'", "אלעזר", "אומר", "אפילו", "הוא", "אומר", "מפי", "השמועה", "והן", "אומרין", "כך", "הוא", "בעינינו", "נהרג", "כדי", "שלא", "ירבו", "מחלוקות", "בישראל", "ואם", "תאמר", "מפני", "מה", "לא", "הרגו", "את", "עקביא", "בן", "מהללאל", "מפני", "שלא", "הורה", "הלכה", "למעשה"]
def context88ap16 : List String := ["הוא", "אומר", "כך", "הוא", "בעיני", "והן", "אומרין", "כך", "הוא", "בעינינו", "אינו", "נהרג", "וכל", "שכן", "הוא", "אומר", "מפי", "השמועה", "והן", "אומרין", "כך", "הוא", "בעינינו", "אינו", "נהרג", "עד", "שיאמר", "כך", "הוא", "בעיני", "והן", "אומרים", "מפי", "השמועה", "תדע", "שהרי", "לא", "הרגו", "את", "עקביא", "בן", "מהללאל"]
def kahanaCriterion (elderReports courtReports : Bool) :=
  !elderReports && courtReports
def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context88ap15.drop 4).take 3 = ["אמר", "רב", "כהנא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context88ap17.drop 0).take 3 = ["ור'", "אלעזר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 11).take 11 = ["מאי", "לאו", "דהוא", "אמר", "מפי", "השמועה", "והם", "אומרין", "כך", "הוא", "בעינינו"]) ∧
    (((context88ap16.drop 25).take 9 = ["עד", "שיאמר", "כך", "הוא", "בעיני", "והן", "אומרים", "מפי", "השמועה"]) ∧ (kahanaCriterion true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e c : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 22).take 10 = ["לא", "הוא", "אומר", "כך", "הוא", "בעיני", "והם", "אומרים", "מפי", "השמועה"]) ∧
    (((context88ap16.drop 25).take 9 = ["עד", "שיאמר", "כך", "הוא", "בעיני", "והן", "אומרים", "מפי", "השמועה"]) ∧ (kahanaCriterion e c = true ↔ e = false ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

end Talmud.ElderAndCourtSourcesReversed
