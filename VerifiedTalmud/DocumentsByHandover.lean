import VerifiedTalmud.Catalog
/-! 77a:1. Record the attribution stated in the ruling. The flag marks an item that is itself words, as Rav Ashi describes a document. -/
namespace Talmud.DocumentsByHandover
open Catalog

def words : List String := ["אמר", "אמימר", "הלכתא", "אותיות", "נקנות", "במסירה", "כרבי", "אמר", "ליה", "רב", "אשי", "לאמימר", "גמרא", "או", "סברא", "אמר", "ליה", "גמרא", "אמר", "רב", "אשי", "סברא", "נמי", "הוא", "דאותיות", "מילי", "נינהו", "ומילי", "במילי", "לא", "מיקנין"]

abbrev followed (p : Person) : Option Person := if p = «amemar» then some «rabi» else none
abbrev acquiredByWords (itemIsWords : Bool) := !itemIsWords

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 1).take 1 = ["אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 9).take 2 = ["רב", "אשי"]) else
  if p = «rabi» then decide ((words.drop 6).take 1 = ["כרבי"]) else
  false

theorem textualCase  :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 3).take 4 = ["אותיות", "נקנות", "במסירה", "כרבי"]) ∧
    (followed «amemar» = some «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 27).take 4 = ["ומילי", "במילי", "לא", "מיקנין"]) ∧
    (acquiredByWords w = false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DocumentsByHandover
