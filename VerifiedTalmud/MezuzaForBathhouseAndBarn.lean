import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11a:10–11. Four named buildings and the places women use for bathing. The first flag marks a house designated for living; a store is exempt, a residence used normally is bound. -/
namespace Talmud.MezuzaForBathhouseAndBarn
open Catalog

def paragraph10 : List String := ["באמת", "אמרו", "בית", "הכסא", "ובית", "הבורסקי", "ובית", "המרחץ", "ובית", "הטבילה", "ושהנשים", "נאותות", "בהן", "פטורים", "מן", "המזוזה", "רב", "כהנא", "מתרץ", "לטעמיה", "ורב", "יהודה", "מתרץ", "לטעמיה"]
def paragraph11 : List String := ["רב", "כהנא", "מתרץ", "לטעמיה", "ביתך", "ביתך", "המיוחד", "לך", "פרט", "לבית", "התבן", "ולבית", "הבקר", "ולבית", "העצים", "ולבית", "האוצרות", "שפטורים", "מן", "המזוזה", "בסתם", "ויש", "שמחייבים", "בסתם", "באמת", "אמרו", "בית", "הכסא", "ובית", "הבורסקי", "ובית", "המרחץ", "ובית", "הטבילה", "ושהנשים", "נאותות", "בהן", "ומאי", "נאותות", "רוחצות", "פטורין", "מן", "המזוזה"]

def words : List String := paragraph10 ++ paragraph11
abbrev exemptHouse (designatedResidence usedForBathing : Bool) := !designatedResidence || usedForBathing

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 20).take 3 = ["ורב", "יהודה", "מתרץ"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph10.drop 16).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (buildings womens : Nat) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 2).take 8 = ["בית", "הכסא", "ובית", "הבורסקי", "ובית", "המרחץ", "ובית", "הטבילה"]) ∧
    (buildings = 4 → womens = 1 → buildings + womens = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 29).take 6 = ["ביתך", "המיוחד", "לך", "פרט", "לבית", "התבן"]) ∧
    (exemptHouse false b = true ∧ exemptHouse true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MezuzaForBathhouseAndBarn
