import VerifiedTalmud.Catalog
/-! 32a:8. Yehuda reports Tarfon. The first word of the phrase is repeated without the noun for palms to develop the binding reading. The Boolean tracks whether the indicated separation of the leaves remains after the action. -/
namespace Talmud.TarfonOnBindingSpreadLeaves
open Catalog

def words : List String := ["ר'", "יהודה", "אומר:", "תניא", "ר'", "יהודה", "אומר", "משום", "ר'", "טרפון", "(ויקרא", "כג,", "מ)", "כפות", "תמרים", "כפות", "אם", "היה", "פרוד", "יכפתנו"]

abbrev leaves119 (spread bound : Bool) := spread && !bound

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 8).take 2 = ["ר'", "טרפון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 3).take 7 = ["תניא", "ר'", "יהודה", "אומר", "משום", "ר'", "טרפון"] ∧
     (words.drop 13).take 3 = ["כפות", "תמרים", "כפות"]) ∧
    (words[13]? = words[15]? ∧ words[14]? = some "תמרים") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 16).take 4 = ["אם", "היה", "פרוד", "יכפתנו"]) ∧
    (leaves119 s true = false ∧ leaves119 s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TarfonOnBindingSpreadLeaves
