import VerifiedTalmud.Catalog
/-! 12a:12–13. Test compatibility with a prohibition under an explicit assumption of compliance. If the act occurred as reported, compliance requires either rejecting the prohibition or supplying an exception. Allow a petition even when conduct was permitted. In the absence of exceptions, the coexistence of the act and the petition does not determine compliance. The proof gives the two possible assessments. -/
namespace Talmud.HezekiahAndTheContestedPrecedent
open Catalog

def paragraph12 : List String := ["תנו", "רבנן", "אין", "מעברין", "את", "השנה", "מפני", "הטומאה"]
def paragraph13 : List String := ["רבי", "יהודה", "אומר", "מעברין", "אמר", "רבי", "יהודה", "מעשה", "בחזקיה", "מלך", "יהודה", "שעיבר", "את", "השנה", "מפני", "הטומאה", "ובקש", "רחמים", "על", "עצמו", "דכתיב", "(דברי", "הימים", "ב", "ל,", "יח)", "כי", "מרבית", "העם", "רבת", "מאפרים", "ומנשה", "יששכר", "וזבולון", "לא", "הטהרו"]

def words : List String := paragraph12 ++ paragraph13
def accepts (prohibit occurred exception : Bool) := !prohibit || !occurred || exception

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["רבי", "יהודה"]) else
  if p = «hezekiah» then decide ((words.drop 16).take 1 = ["בחזקיה"]) else
  false

theorem textualCase (p e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 2).take 6 = ["אין", "מעברין", "את", "השנה", "מפני", "הטומאה"] ∧
     (words.drop 15).take 9 = ["מעשה", "בחזקיה", "מלך", "יהודה", "שעיבר", "את", "השנה", "מפני", "הטומאה"]) ∧
    (accepts p true e = true ↔ p = false ∨ e = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 24).take 4 = ["ובקש", "רחמים", "על", "עצמו"] ∧
     (words.drop 42).take 2 = ["לא", "הטהרו"] ∧
     (words.drop 8).take 4 = ["רבי", "יהודה", "אומר", "מעברין"]) ∧
    (¬ ∃ f : Bool → Bool → Bool, ∀ p, f true true = accepts p true false) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.HezekiahAndTheContestedPrecedent
