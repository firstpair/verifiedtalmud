import VerifiedTalmud.Catalog
/-! 143a:6–7. A true flag marks inferior produce set aside for superior. Rabbi Ila is not linked in Lean because the catalog entry is uncertain. Take five women including two sisters. The objection is reported in Rav Avya’s name, and he has no catalog entry. -/
namespace Talmud.InferiorTerumahAndFiveWomen
open Catalog

def paragraph6 : List String := ["דאמר", "רבי", "אילעא", "מנין", "לתורם", "מן", "הרע", "על", "היפה", "שתרומתו", "תרומה", "שנאמר", "(במדבר", "יח,", "לב)", "ולא", "תשאו", "עליו", "חטא", "בהרימכם", "את", "חלבו", "ממנו", "ואם", "אינו", "קדוש", "נשיאות", "חטא", "למה", "מכאן", "לתורם", "מן", "הרע", "על", "היפה", "שתרומתו", "תרומה"]
def paragraph7 : List String := ["אמר", "ליה", "רב", "מרדכי", "לרב", "אשי", "מתיב", "רב", "אויא", "תיובתא", "מעשה", "בחמש", "נשים", "ובהן", "שתי", "אחיות", "וליקט", "אחד", "כלכלה", "של", "תאנים", "ושלהן", "היתה", "ושל", "שביעית", "היתה", "ואמר", "הרי", "כולכן", "מקודשות", "לי", "בכלכלה", "זאת", "וקבלה", "אחת", "מהן", "ע\"י", "כולן", "אמרו", "חכמים", "אין", "אחיות", "מקודשות"]

def words : List String := paragraph6 ++ paragraph7
abbrev valid (_inferior : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-mordekhai» then decide ((words.drop 40).take 1 = ["מרדכי"]) else
  if p = «rav-ashi» then decide ((words.drop 41).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 7 = ["לתורם", "מן", "הרע", "על", "היפה", "שתרומתו", "תרומה"]) ∧
    (valid i = valid (!i)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (w s : Nat) :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 47).take 6 = ["מעשה", "בחמש", "נשים", "ובהן", "שתי", "אחיות"]) ∧
    (w = 5 → s = 2 → w - s = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.InferiorTerumahAndFiveWomen
