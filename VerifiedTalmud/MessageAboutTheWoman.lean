import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66b:6. The recipient, Rabba son of Rav Huna Zuti at Neharde’a, is not linked. The paragraph breaks off before the instruction itself. -/
namespace Talmud.MessageAboutTheWoman
open Catalog

def words : List String := ["שלח", "ליה", "רב", "נחמיה", "בריה", "דרב", "יוסף", "לרבה", "בריה", "דרב", "הונא", "זוטי", "לנהרדעא", "כי", "אתיא", "הך", "איתתא", "לקמך"]

abbrev sender (aboutTheWoman : Bool) : Option Person := if aboutTheWoman then some «rav-nehemyah-b-rav-yosef» else none
abbrev parties : List String := ["sender", "recipient", "woman"]

def inPassage (p : Person) : Bool :=
  if p = «rav-nehemyah-b-rav-yosef» then decide ((words.drop 3).take 4 = ["נחמיה", "בריה", "דרב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-nehemyah-b-rav-yosef» = true ∧
     (words.drop 0).take 7 = ["שלח", "ליה", "רב", "נחמיה", "בריה", "דרב", "יוסף"]) ∧
    (sender true = some «rav-nehemyah-b-rav-yosef») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nehemyah-b-rav-yosef» = true ∧
     (words.drop 13).take 5 = ["כי", "אתיא", "הך", "איתתא", "לקמך"]) ∧
    (parties.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MessageAboutTheWoman
