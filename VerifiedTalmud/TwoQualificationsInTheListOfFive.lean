import VerifiedTalmud.Catalog
/-! 17a:7–8. Rabbi Shimon ben Yohai’s list begins at 17a:4. Compare the bare description with the qualification supplied here as a textual distinction. Hold public disposal fixed. The three flags encode the tool, both sets, and no subsequent cutting. This tracks the scope of an ancient warning without asserting a causal effect. -/
namespace Talmud.TwoQualificationsInTheListOfFive
open Catalog

def paragraph7 : List String := ["והלן", "בבית", "הקברות", "כדי", "שתשרה", "עליו", "רוח", "טומאה", "זימנין", "דמסכנין", "ליה"]
def paragraph8 : List String := ["והנוטל", "צפרניו", "וזורקן", "לרשות", "הרבים", "מפני", "שאשה", "מעוברת", "עוברת", "עליהן", "ומפלת", "ולא", "אמרן", "אלא", "דשקיל", "בגנוסטרי", "ולא", "אמרן", "אלא", "דשקיל", "דידיה", "ודכרעיה", "ולא", "אמרן", "אלא", "דלא", "גז", "מידי", "בתרייהו", "אבל", "גז", "מידי", "בתרייהו", "לית", "לן", "בה", "ולא", "היא", "לכולה", "מילתא", "חיישינן"]

def words : List String := paragraph7 ++ paragraph8
def context17ap4 : List String := ["אמר", "ר\"ש", "בן", "יוחי", "ה'", "דברים", "הן", "שהעושה", "אותן", "מתחייב", "בנפשו", "ודמו", "בראשו", "האוכל", "שום", "קלוף", "ובצל", "קלוף", "וביצה", "קלופה", "והשותה", "משקין", "מזוגין", "שעבר", "עליהן", "הלילה", "והלן", "בבית", "הקברות", "והנוטל", "צפרניו", "וזורקן", "לרה\"ר", "והמקיז", "דם", "ומשמש", "מטתו"]
abbrev cemetery2075 (stay purpose : Bool) := stay && purpose
abbrev restricted2075 (tool both last : Bool) := tool && both && last
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context17ap4.drop 1).take 3 = ["ר\"ש", "בן", "יוחי"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 8 = ["והלן", "בבית", "הקברות", "כדי", "שתשרה", "עליו", "רוח", "טומאה"]) ∧
    (cemetery2075 s p ≠ s ↔ s = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (t b l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 5 = ["והנוטל", "צפרניו", "וזורקן", "לרשות", "הרבים"] ∧
     (words.drop 47).take 5 = ["ולא", "היא", "לכולה", "מילתא", "חיישינן"]) ∧
    (restricted2075 t b l ≠ true ↔ t = false ∨ b = false ∨ l = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> cases l <;> decide

end Talmud.TwoQualificationsInTheListOfFive
