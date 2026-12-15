import VerifiedTalmud.Catalog
/-! 19b:2. He deems green blood impure, a fifth color beside the four; the flag says the count follows Akavya. “Her blood” twice gives four, so Akavya’s fifth exceeds the count the verses give. -/
namespace Talmud.AkavyaAndTheFifthColor
open Catalog

def words : List String := ["הירוק", "עקביא", "בן", "מהללאל", "מטמא", "ולית", "ליה", "לעקביא", "דמיה", "דמיה", "הרי", "כאן", "ארבעה"]

abbrev impureColors (akavya : Bool) : Nat := if akavya then 5 else 4

def inPassage (p : Person) : Bool :=
  if p = «akavyah-b-mahalalel» then decide ((words.drop 1).take 3 = ["עקביא", "בן", "מהללאל"]) else
  false

theorem textualCase  :
    (inPassage «akavyah-b-mahalalel» = true ∧
     (words.drop 0).take 5 = ["הירוק", "עקביא", "בן", "מהללאל", "מטמא"]) ∧
    (impureColors true = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «akavyah-b-mahalalel» = true ∧
     (words.drop 8).take 5 = ["דמיה", "דמיה", "הרי", "כאן", "ארבעה"]) ∧
    (impureColors false = 4 ∧ impureColors true - impureColors false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkavyaAndTheFifthColor
