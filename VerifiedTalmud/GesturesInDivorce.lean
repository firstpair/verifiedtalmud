import VerifiedTalmud.Catalog
/-! 59a:11–13. The second flag marks bills of divorce as against movable goods. On this version the dispute extends to both. -/
namespace Talmud.GesturesInDivorce
open Catalog

def paragraph11 : List String := ["גמ׳", "א\"ר", "נחמן", "מחלוקת", "במטלטלין", "אבל", "בגיטין", "דברי", "הכל", "ברמיזה"]
def paragraph12 : List String := ["פשיטא", "במטלטלין", "תנן", "מהו", "דתימא", "אף", "במטלטלין", "קמ\"ל"]
def paragraph13 : List String := ["איכא", "דאמרי", "א\"ר", "נחמן", "כמחלוקת", "במטלטלין", "כך", "מחלוקת", "בגיטין", "והאנן", "במטלטלין", "תנן", "אימא", "אף", "במטלטלין:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev disputed (secondVersion gittin : Bool) := secondVersion || !gittin

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 7 = ["מחלוקת", "במטלטלין", "אבל", "בגיטין", "דברי", "הכל", "ברמיזה"]) ∧
    (disputed false g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 5 = ["כמחלוקת", "במטלטלין", "כך", "מחלוקת", "בגיטין"]) ∧
    (disputed true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GesturesInDivorce
