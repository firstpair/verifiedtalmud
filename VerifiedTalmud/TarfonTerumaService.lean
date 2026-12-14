import VerifiedTalmud.Catalog
/-! 72b:27. The flags record a Temple rite and the eating of teruma. The surrounding question is where teruma is called service. If teruma is left out of account, service reduces to the Temple rite, which was not available. -/
namespace Talmud.TarfonTerumaService
open Catalog

def words : List String := ["ותרומה", "היכא", "איקרי", "עבודה", "דתניא", "מעשה", "בר'", "טרפון", "שלא", "בא", "אמש", "לביהמ\"ד", "לשחרית", "מצאו", "רבן", "גמליאל", "אמר", "לו", "מפני", "מה", "לא", "באת", "אמש", "לבית", "המדרש", "אמר", "לו", "עבודה", "עבדתי", "אמר", "לו", "כל", "דבריך", "אינן", "אלא", "דברי", "תימה", "וכי", "עבודה", "בזמן", "הזה", "מנין", "אמר", "לו", "הרי", "הוא", "אומר"]

abbrev service (temple teruma : Bool) := temple || teruma

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 7).take 1 = ["טרפון"]) else
  if p = «rabban-gamliel» then decide ((words.drop 15).take 1 = ["גמליאל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 27).take 2 = ["עבודה", "עבדתי"]) ∧
    (service false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 37).take 5 = ["וכי", "עבודה", "בזמן", "הזה", "מנין"]) ∧
    (service m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TarfonTerumaService
