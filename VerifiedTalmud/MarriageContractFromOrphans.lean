import VerifiedTalmud.Catalog
/-! 49b:9–10. Grades: 0 inferior, 1 intermediate, 2 superior. A marriage contract is paid from inferior land only when collected from the orphans; from the husband himself it is paid from intermediate land. The first flag marks collection from orphans, the second a marriage contract. From orphans every claim is paid from inferior land, so the marriage contract would need no special mention; damages from the man himself are paid from superior land. -/
namespace Talmud.MarriageContractFromOrphans
open Catalog

def paragraph9 : List String := ["כתובת", "אשה", "בזיבורית:", "אמר", "מר", "זוטרא", "בריה", "דרב", "נחמן", "לא", "אמרן", "אלא", "מיתמי", "אבל", "מיניה", "דידיה", "בבינונית"]
def paragraph10 : List String := ["מיתמי", "מאי", "איריא", "כתובת", "אשה", "אפילו", "כל", "מילי", "נמי", "דהא", "תנן", "אין", "נפרעים", "מנכסי", "יתומים", "אלא", "מן", "הזיבורית", "אלא", "לאו", "מיניה"]

def words : List String := paragraph9 ++ paragraph10
abbrev grade (fromOrphans isKetubah : Bool) : Nat := if fromOrphans then 0 else if isKetubah then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-nachman» then decide ((words.drop 3).take 6 = ["אמר", "מר", "זוטרא", "בריה", "דרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     (words.drop 9).take 8 = ["לא", "אמרן", "אלא", "מיתמי", "אבל", "מיניה", "דידיה", "בבינונית"]) ∧
    (grade true true = 0 ∧ grade false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     (words.drop 28).take 7 = ["אין", "נפרעים", "מנכסי", "יתומים", "אלא", "מן", "הזיבורית"]) ∧
    (grade true k = 0 ∧ grade false false = 2) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.MarriageContractFromOrphans
