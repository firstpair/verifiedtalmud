import VerifiedTalmud.Catalog
/-! 43b:9–11. Yohanan’s report in Elazar’s name places the change at the crossing, as does Yehudah. Nehemiyah denies collective liability for hidden acts throughout. Track eligibility for liability, not an automatic penalty. The time boundary shifts to public wrongdoing. The model concerns the community’s responsibility for an individual. -/
namespace Talmud.CollectiveResponsibilityAtTheJordan
open Catalog

def paragraph9 : List String := ["ועד", "השתא", "מאי", "טעמא", "לא", "איענוש", "א\"ר", "יוחנן", "משום", "ר'", "אלעזר", "בר'", "שמעון", "לפי", "שלא", "ענש", "על", "הנסתרות", "עד", "שעברו", "ישראל", "את", "הירדן"]
def paragraph10 : List String := ["כתנאי", "(דברים", "כט,", "כח)", "הנסתרות", "לה'", "אלהינו", "והנגלות", "לנו", "ולבנינו", "עד", "עולם", "למה", "נקוד", "על", "לנו", "ולבנינו", "ועל", "עי\"ן", "שבעד", "מלמד", "שלא", "ענש", "על", "הנסתרות", "עד", "שעברו", "ישראל", "את", "הירדן", "דברי", "ר'", "יהודה"]
def paragraph11 : List String := ["א\"ל", "ר'", "נחמיה", "וכי", "ענש", "על", "הנסתרות", "לעולם", "והלא", "כבר", "נאמר", "עד", "עולם", "אלא", "כשם", "שלא", "ענש", "על", "הנסתרות", "כך", "לא", "ענש", "על", "עונשין", "שבגלוי", "עד", "שעברו", "ישראל", "את", "הירדן", "אלא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev hiddenLiability (yehudah crossed : Bool) := yehudah && crossed
abbrev nehemiyahCase (hidden crossed : Bool) := !hidden && crossed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 10).take 3 = ["אלעזר", "בר'", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 55).take 1 = ["יהודה"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 58).take 1 = ["נחמיה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 13).take 10 = ["לפי", "שלא", "ענש", "על", "הנסתרות", "עד", "שעברו", "ישראל", "את", "הירדן"] ∧
     (words.drop 43).take 10 = ["מלמד", "שלא", "ענש", "על", "הנסתרות", "עד", "שעברו", "ישראל", "את", "הירדן"]) ∧
    ((hiddenLiability true c ≠ hiddenLiability false c) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 59).take 5 = ["וכי", "ענש", "על", "הנסתרות", "לעולם"] ∧
     (words.drop 75).take 11 = ["כך", "לא", "ענש", "על", "עונשין", "שבגלוי", "עד", "שעברו", "ישראל", "את", "הירדן"]) ∧
    ((nehemiyahCase h false ≠ nehemiyahCase h true) ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CollectiveResponsibilityAtTheJordan
