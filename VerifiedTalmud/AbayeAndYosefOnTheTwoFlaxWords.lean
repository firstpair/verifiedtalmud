import VerifiedTalmud.Catalog
/-! 20b:7. Remove the prefixed preposition from the last word of the quotation. Its consonants then match the proposed gloss exactly. The parenthetical objection contains both. Dropping the first prefix from each occurrence of the original term produces the same consonants, distinct from the gloss. -/
namespace Talmud.AbayeAndYosefOnTheTwoFlaxWords
open Catalog

def words : List String := ["ולא", "בחוסן:", "אמר", "רב", "יוסף", "נעורת", "של", "פשתן", "אמר", "ליה", "אביי", "והכתיב", "(ישעיהו", "א,", "לא)", "והיה", "החסון", "לנעורת", "(מכלל", "דחוסן", "לאו", "נעורת", "הוא)", "אלא", "אמר", "אביי", "כיתנא", "דדייק", "ולא", "נפיץ:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def firstTerm := letters (((words.drop 1).take 1).headD "")
def suggested := letters (((words.drop 5).take 1).headD "")

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 3 = ["נעורת", "של", "פשתן"] ∧
     (words.drop 15).take 3 = ["והיה", "החסון", "לנעורת"]) ∧
    ((letters (((words.drop 17).take 1).headD "")).tail = suggested ∧ firstTerm.tail ≠ suggested) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 1).take 1 = ["בחוסן:"] ∧
     (words.drop 18).take 4 = ["(מכלל", "דחוסן", "לאו", "נעורת"] ∧
     (words.drop 26).take 4 = ["כיתנא", "דדייק", "ולא", "נפיץ:"]) ∧
    (let changed := letters (((words.drop 19).take 1).headD ""); firstTerm.tail = changed.tail ∧ changed.tail ≠ suggested) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeAndYosefOnTheTwoFlaxWords
