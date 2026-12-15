import VerifiedTalmud.Catalog
/-! 61b:8–9. The first flag marks a vow of a burnt offering, the second naziriteship. The verse covers the offering and excludes naziriteship. The verse mentions a nazirite but not a permanent one, so the exclusion is not limited to that. -/
namespace Talmud.NotAPermanentNazirite
open Catalog

def paragraph8 : List String := ["אמרי", "אי", "משום", "קרבן", "לאו", "מהכא", "נפקא", "ליה", "אלא", "מהתם", "לעולה", "פרט", "לנזירות", "דברי", "ר'", "יוסי", "הגלילי"]
def paragraph9 : List String := ["אימא", "בני", "ישראל", "נוזרין", "נזירות", "עולם", "ואין", "העובדי", "כוכבים", "נוזרים", "נזירות", "עולם", "יכול", "לא", "יהו", "נזירים", "תלמוד", "לומר", "איש", "א\"ר", "יוחנן", "מי", "כתיב", "נזיר", "עולם"]

def words : List String := paragraph8 ++ paragraph9
abbrev burntOnly (vowBurnt nazir : Bool) : Bool := vowBurnt && !nazir
abbrev exclusionLimited (saysPermanent saysNazir : Bool) : Bool := saysPermanent && saysNazir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 14).take 3 = ["ר'", "יוסי", "הגלילי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 37).take 1 = ["יוחנן"]) else
  false

theorem textualCase (b n : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 3 = ["לעולה", "פרט", "לנזירות"]) ∧
    (burntOnly b n = true ↔ b = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 4 = ["מי", "כתיב", "נזיר", "עולם"]) ∧
    (exclusionLimited false true = false ∧ exclusionLimited true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotAPermanentNazirite
