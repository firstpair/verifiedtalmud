import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 96a:13. The flag marks that Gabriel stopped him, the number counts the paces run. He was stopped after four paces, so his reward stayed limited. Had he run beyond the four paces unstopped, there would have been no remedy for Israel’s enemies. -/
namespace Talmud.GabrielStoppedThePursuit
open Catalog

def words : List String := ["רהט", "בתריה", "כדרהיט", "ארבע", "פסיעות", "אתא", "גבריאל", "ואוקמיה", "אמר", "ר'", "יוחנן", "אילמלא", "(לא)", "בא", "גבריאל", "והעמידו", "לא", "היה", "תקנה", "לשונאיהם", "של", "ישראל"]

abbrev noRemedy (gabrielStopped : Bool) (paces : Nat) : Bool := !gabrielStopped && decide (paces > 4)

def inPassage (p : Person) : Bool :=
  if p = «gabriel» then decide ((words.drop 5).take 2 = ["אתא", "גבריאל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["יוחנן", "אילמלא"]) else
  false

theorem textualCase  :
    (inPassage «gabriel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["רהט", "בתריה", "כדרהיט", "ארבע", "פסיעות"]) ∧
    (noRemedy true 4 = false ∧ noRemedy true 100 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «gabriel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 6 = ["בא", "גבריאל", "והעמידו", "לא", "היה", "תקנה"]) ∧
    (noRemedy g 5 = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GabrielStoppedThePursuit
