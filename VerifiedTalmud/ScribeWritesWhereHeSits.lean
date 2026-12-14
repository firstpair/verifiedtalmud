import VerifiedTalmud.Catalog
/-! 80a:17–18. If the husband’s place was changed, the Mishnah states that case later. The clause is therefore read of the scribe. The first flag says the scribe sits in Shili, the second that he writes Shili. Where the matter was handed to him does not count. -/
namespace Talmud.ScribeWritesWhereHeSits
open Catalog

def paragraph17 : List String := ["היה", "במזרח", "וכתב", "במערב:", "מאן", "אילימא", "בעל", "היינו", "שינה", "שמו", "ושמה", "שם", "עירו", "ושם", "עירה"]
def paragraph18 : List String := ["אלא", "לאו", "סופר", "כדאמר", "להו", "רב", "לספריה", "וכן", "אמר", "להו", "רב", "הונא", "לספריה", "כי", "יתביתו", "בשילי", "כתובו", "בשילי", "ואע\"ג", "דמימסרן", "לכו", "מילי", "בהיני", "וכי", "יתביתו", "בהיני", "כתובו", "בהיני", "ואע\"ג", "דמימסרן", "לכו", "מילי", "בשילי"]

def words : List String := paragraph17 ++ paragraph18
abbrev newCase (husbandChanged scribeChanged : Bool) := scribeChanged && !husbandChanged
abbrev placeCorrect (sitsInShili writesShili : Bool) := sitsInShili == writesShili

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 20).take 2 = ["רב", "לספריה"]) else
  if p = «rav-huna» then decide ((words.drop 25).take 3 = ["רב", "הונא", "לספריה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 7).take 8 = ["היינו", "שינה", "שמו", "ושמה", "שם", "עירו", "ושם", "עירה"]) ∧
    (newCase h true = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 28).take 5 = ["כי", "יתביתו", "בשילי", "כתובו", "בשילי"]) ∧
    (placeCorrect true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ScribeWritesWhereHeSits
