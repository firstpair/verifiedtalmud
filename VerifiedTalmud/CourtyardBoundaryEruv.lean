import VerifiedTalmud.Catalog
/-! 46b:1–2. The first flag marks an eruv of courtyards, the second the knowledge of the person included. An eruv of boundaries made without the person’s knowledge is the excluded case. -/
namespace Talmud.CourtyardBoundaryEruv
open Catalog

def paragraph1 : List String := ["ורב", "פפא", "אמר", "איצטריך", "ס\"ד", "אמינא", "הני", "מילי", "בעירובי", "חצירות", "אבל", "בעירובי", "תחומין", "אימא", "לא", "צריכא"]
def paragraph2 : List String := ["ומנא", "תימרא", "דשני", "לן", "בין", "עירובי", "חצירות", "לעירובי", "תחומין", "דתנן", "א\"ר", "יהודה", "במה", "דברים", "אמורים", "בעירובי", "תחומין", "אבל", "בעירובי", "חצירות", "מערבין", "בין", "לדעת", "ובין", "שלא", "לדעת", "שזכין", "לאדם", "שלא", "בפניו", "ואין", "חבין", "לאדם", "אלא", "בפניו"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid (courtyard consent : Bool) := courtyard || consent

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 1 = ["פפא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 1 = ["יהודה"]) else
  false

theorem textualCase (c k : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 9 = ["הני", "מילי", "בעירובי", "חצירות", "אבל", "בעירובי", "תחומין", "אימא", "לא"]) ∧
    (valid c k = valid (!c) k ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases k <;> decide

theorem consequence (c k : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 6 = ["מערבין", "בין", "לדעת", "ובין", "שלא", "לדעת"]) ∧
    (valid c k = false ↔ c = false ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases k <;> decide

end Talmud.CourtyardBoundaryEruv
