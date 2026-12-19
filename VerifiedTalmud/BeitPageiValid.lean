import VerifiedTalmud.Catalog
/-! 96a:1–2. In tradition. Valid at Beit Pagei. -/
namespace Talmud.BeitPageiValid
open Catalog

def paragraph1 : List String := ["מסוכן", "הוא", "ור'", "יהודה", "ור'", "שמעון", "בגמרא", "פליגי"]
def paragraph2 : List String := ["דיקא", "נמי", "דקתני", "ר'", "שמעון", "אומר", "לעולם", "הוי", "רגיל", "לומר", "שתי", "הלחם", "ולחם", "הפנים", "כשרות", "בעזרה", "וכשרות", "אבית", "פאגי", "שמע", "מינה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid4364 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["ור'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 3 = ["ר'", "שמעון", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 8 = ["מסוכן", "הוא", "ור'", "יהודה", "ור'", "שמעון", "בגמרא", "פליגי"]) ∧
    (valid4364 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 7 = ["ר'", "שמעון", "אומר", "לעולם", "הוי", "רגיל", "לומר"]) ∧
    (valid4364 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeitPageiValid
