import VerifiedTalmud.Catalog
/-! 15a:1–2. The flags mark that the person is ostracized and that he is a leper. Either status forbids cutting hair and laundering. The flags mark death while still under the ban and a heap of stones. Not a heap like Achan’s, but a single large stone placed on the coffin of one who died under the ban. -/
namespace Talmud.LargeStoneOnTheCoffin
open Catalog

def paragraph1 : List String := ["מנודין", "ומצורעין", "מה", "הן", "בתספורת", "ת\"ש", "מנודין", "ומצורעין", "אסורין", "לספר", "ולכבס"]
def paragraph2 : List String := ["מנודה", "שמת", "ב\"ד", "סוקלין", "את", "ארונו", "ר'", "יהודה", "אומר", "לא", "שיעמידו", "עליו", "גל", "אבנים", "כגלו", "של", "עכן", "אלא", "ב\"ד", "שולחין", "ומניחין", "אבן", "גדולה", "על", "ארונו", "ללמדך", "שכל", "המתנדה", "ומת", "בנידויו", "ב\"ד", "סוקלין", "את", "ארונו"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayCut (ostracized leper : Bool) : Bool := !(ostracized || leper)
abbrev markOnCoffin (diedInBan heap : Bool) : Bool := diedInBan && !heap

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 3 = ["ר'", "יהודה", "אומר"]) else
  if p = «achan» then decide ((words.drop 25).take 3 = ["כגלו", "של", "עכן"]) else
  false

theorem textualCase (o l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «achan» = true ∧
     (words.drop 6).take 5 = ["מנודין", "ומצורעין", "אסורין", "לספר", "ולכבס"]) ∧
    (mayCut false false = true ∧ mayCut true l = false ∧ mayCut o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases l <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «achan» = true ∧
     (words.drop 28).take 8 = ["אלא", "ב\"ד", "שולחין", "ומניחין", "אבן", "גדולה", "על", "ארונו"]) ∧
    (markOnCoffin true false = true ∧ markOnCoffin false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LargeStoneOnTheCoffin
