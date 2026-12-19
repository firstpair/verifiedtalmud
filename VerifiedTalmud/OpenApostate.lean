import VerifiedTalmud.Catalog
/-! 69a:7–8. Cannot. Yehuda. -/
namespace Talmud.OpenApostate
open Catalog

def paragraph7 : List String := ["כמאן", "אזלא", "הא", "דתניא", "מומר", "וגילוי", "פנים", "הרי", "זה", "אינו", "מבטל", "רשות", "גילוי", "פנים", "מומר", "הוי"]
def paragraph8 : List String := ["אלא", "מומר", "בגילוי", "פנים", "אינו", "יכול", "לבטל", "רשות", "כמאן", "כר'", "יהודה"]

def words : List String := paragraph7 ++ paragraph8
abbrev cancels5100 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 2 = ["כר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 8 = ["מומר", "וגילוי", "פנים", "הרי", "זה", "אינו", "מבטל", "רשות"]) ∧
    (cancels5100 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 3 = ["כמאן", "כר'", "יהודה"]) ∧
    (cancels5100 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpenApostate
