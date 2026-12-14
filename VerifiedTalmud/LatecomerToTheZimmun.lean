import VerifiedTalmud.Catalog
/-! 45b:20–21. Code “Blessed and blessed be He” as zero and “amen” as one. The flag marks that he found them saying “Let us bless” rather than “Blessed be”, the cases to which the next paragraph assigns the two answers. Each answer belongs to a different case, so in neither case do both sages speak. -/
namespace Talmud.LatecomerToTheZimmun
open Catalog

def paragraph20 : List String := ["בא", "ומצאן", "כשהן", "מברכים", "מהו", "אומר", "אחריהם", "רב", "זביד", "אמר", "ברוך", "ומבורך", "רב", "פפא", "אמר", "עונה", "אמן"]
def paragraph21 : List String := ["ולא", "פליגי", "הא", "דאשכחינהו", "דקא", "אמרי", "נברך", "והא", "דאשכחינהו", "דקא", "אמרי", "ברוך", "אשכחינהו", "דקא", "אמרי", "נברך", "אומר", "ברוך", "ומבורך", "אשכחינהו", "דקא", "אמרי", "ברוך", "עונה", "אמן"]

def words : List String := paragraph20 ++ paragraph21
abbrev reply (p : Person) (heardLetUsBless : Bool) : Option Nat := if p = «rav-zevid» then (if heardLetUsBless then some 0 else none) else if p = «rav-pappa» then (if heardLetUsBless then none else some 1) else none

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 7).take 3 = ["רב", "זביד", "אמר"]) else
  if p = «rav-pappa» then decide ((words.drop 12).take 4 = ["רב", "פפא", "אמר", "עונה"]) else
  false

theorem textualCase  :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 7).take 10 = ["רב", "זביד", "אמר", "ברוך", "ומבורך", "רב", "פפא", "אמר", "עונה", "אמן"]) ∧
    (reply «rav-zevid» true = some 0 ∧ reply «rav-pappa» false = some 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 17).take 2 = ["ולא", "פליגי"]) ∧
    (reply «rav-zevid» h = none ∨ reply «rav-pappa» h = none) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LatecomerToTheZimmun
