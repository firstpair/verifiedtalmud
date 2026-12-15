import VerifiedTalmud.Catalog
/-! 88b:7–8. The first flag marks the growth in number of the disciples of Shammai and Hillel, the second that they attended their masters fully; disputes grew because they did not. The first flag marks a wise person, the second a humble one; the Sanhedrin appoints one who is both. -/
namespace Talmud.DisciplesWhoDidNotAttend
open Catalog

def paragraph7 : List String := ["משרבו", "תלמידי", "שמאי", "והלל", "שלא", "שמשו", "כל", "צרכן", "רבו", "מחלוקת", "בישראל", "ונעשית", "תורה", "כשתי", "תורות"]
def paragraph8 : List String := ["משם", "כותבין", "ושולחין", "בכל", "מקומות", "כל", "מי", "שהוא", "חכם", "ושפל", "ברך", "ודעת", "הבריות", "נוחה", "הימנו", "יהא", "דיין", "בעירו", "משם", "מעלין", "אותו", "להר", "הבית", "משם", "לעזרה", "משם", "ללשכת", "הגזית"]

def words : List String := paragraph7 ++ paragraph8
abbrev disputesGrow (manyDisciples servedFully : Bool) : Bool := manyDisciples && !servedFully
abbrev mayJudge (wise humble : Bool) : Bool := wise && humble

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 2).take 1 = ["שמאי"]) else
  if p = «hillel» then decide ((words.drop 3).take 1 = ["והלל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 0).take 10 = ["משרבו", "תלמידי", "שמאי", "והלל", "שלא", "שמשו", "כל", "צרכן", "רבו", "מחלוקת"]) ∧
    (disputesGrow true false = true ∧ disputesGrow d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (h : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 20).take 6 = ["כל", "מי", "שהוא", "חכם", "ושפל", "ברך"]) ∧
    (mayJudge true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DisciplesWhoDidNotAttend
