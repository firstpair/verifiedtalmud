import VerifiedTalmud.Catalog
/-! 101a:3. The first flag marks an object that landed on the basket, the second a basket four by four, the third the principle that its partitions are lowered to the ground. He holds one liable, as for throwing into a private domain. The flags are as before. Liability shows that the partitions are considered lowered, so the same should apply to the raft, if it is wide enough. -/
namespace Talmud.BasketOnAPoleInThePublicDomain
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "נחמן", "ולימא", "גוד", "אחית", "מחיצתא", "מי", "לא", "תניא", "ר'", "יוסי", "בר'", "יהודה", "אומר", "נעץ", "קנה", "ברה\"ר", "ובראשו", "טרסקל", "וזרק", "ונח", "על", "גביו", "חייב", "אלמא", "אמרינן", "גוד", "אחית", "מחיצתא", "ה\"נ", "נימא", "גוד", "אחית", "מחיצתא"]

abbrev liable (lands fourByFour lowerPartition : Bool) : Bool := lands && fourByFour && lowerPartition

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רב", "נחמן"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 11).take 4 = ["ר'", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 16).take 5 = ["נעץ", "קנה", "ברה\"ר", "ובראשו", "טרסקל"]) ∧
    (liable true true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 26).take 5 = ["אלמא", "אמרינן", "גוד", "אחית", "מחיצתא"]) ∧
    (liable true w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BasketOnAPoleInThePublicDomain
