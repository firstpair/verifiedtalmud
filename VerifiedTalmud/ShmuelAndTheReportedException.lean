import VerifiedTalmud.Catalog
/-! 113b:11. Shmuel’s own treatment of meat in milk and his report in Rabbi Elazar’s name about teruma have opposite effects for overlapping prohibitions. If both must express a single general rule, one case must be exceptional. The third reply distinguishes the teacher from the reporter. Isolate these three answers to the difficulty, without identifying the teacher beyond the supplied name. -/
namespace Talmud.ShmuelAndTheReportedException
open Catalog

def words : List String := ["ואיבעית", "אימא", "הא", "דידיה", "הא", "דרביה"]

def context113bp9 : List String := ["וסבר", "שמואל", "איסור", "חל", "על", "איסור", "והאמר", "שמואל", "משום", "ר'", "אלעזר", "מנין", "לכהן", "טמא", "שאכל", "תרומה", "טמאה", "שאינו", "במיתה", "שנאמר", "(ויקרא", "כב,", "ט)", "ומתו", "בו", "כי", "יחללוהו", "פרט", "לזו", "שמחוללת", "ועומדת"]
def context113bp10 : List String := ["איבעית", "אימא", "בעלמא", "איסור", "חל", "על", "איסור", "ושאני", "התם", "דמיעט", "רחמנא", "ומתו", "בו", "איבעית", "אימא", "בעלמא", "קסבר", "שמואל", "אין", "איסור", "חל", "על", "איסור", "ושאני", "הכא", "דרבי", "רחמנא", "גדי"]
def fits (oneAuthority exceptionMilk exceptionTeruma : Bool) :=
  !oneAuthority || exceptionMilk || exceptionTeruma
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context113bp9.drop 6).take 2 = ["והאמר", "שמואל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["הא", "דידיה", "הא", "דרביה"]) ∧
    (((context113bp9.drop 8).take 3 = ["משום", "ר'", "אלעזר"] ∧ (context113bp10.drop 7).take 4 = ["ושאני", "התם", "דמיעט", "רחמנא"] ∧ (context113bp10.drop 23).take 5 = ["ושאני", "הכא", "דרבי", "רחמנא", "גדי"]) ∧ (fits true a b = true ↔ a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (single : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["ואיבעית", "אימא", "הא", "דידיה", "הא", "דרביה"]) ∧
    (((context113bp9.drop 8).take 3 = ["משום", "ר'", "אלעזר"] ∧ (context113bp10.drop 7).take 4 = ["ושאני", "התם", "דמיעט", "רחמנא"] ∧ (context113bp10.drop 23).take 5 = ["ושאני", "הכא", "דרבי", "רחמנא", "גדי"]) ∧ (fits single false false = true ↔ single = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases single <;> decide

end Talmud.ShmuelAndTheReportedException
