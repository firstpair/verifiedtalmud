import VerifiedTalmud.Catalog
/-! 28a:3–5. Restrict the alternatives to a priest equally learned or unlearned. Unconditional yielding includes the unlearned High Priest. Deference for priesthood among equals preserves the practice without yielding to an unlearned priest. -/
namespace Talmud.PriestlyPrecedenceAmongScholarlyEquals
open Catalog

def paragraph3 : List String := ["ולא", "ברכתי", "לפני", "כהן"]
def paragraph4 : List String := ["למימרא", "דמעליותא", "היא", "והא", "א\"ר", "יוחנן", "כל", "תלמיד", "חכם", "שמברך", "לפניו", "אפילו", "כ\"ג", "עם", "הארץ", "אותו", "ת\"ח", "חייב", "מיתה", "שנאמר", "(משלי", "ח,", "לו)", "כל", "משנאי", "אהבו", "מות", "אל", "תקרי", "משנאי", "אלא", "משניאי"]
def paragraph5 : List String := ["כי", "קאמר", "איהו", "בשוין"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev defer134 (priest equal : Bool) := priest && equal
abbrev objection134 (equal yields : Bool) := !equal && yields

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["ולא", "ברכתי", "לפני", "כהן"] ∧
     (words.drop 15).take 4 = ["אפילו", "כ\"ג", "עם", "הארץ"]) ∧
    (objection134 e true = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 4 = ["כי", "קאמר", "איהו", "בשוין"]) ∧
    (objection134 e (defer134 true e) = false ∧ defer134 true true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PriestlyPrecedenceAmongScholarlyEquals
