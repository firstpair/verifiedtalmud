import VerifiedTalmud.Catalog
/-! 11b:22. Assign the two interpretations in either order. Exactly one list contains David and the three examples together have no duplication. Each possible assignment changes the examples for both speakers. The text leaves the two voices unnamed within the pair. -/
namespace Talmud.MidwifeHousesUnordered
open Catalog

def words : List String := ["(שמות", "א,", "כא)", "ויהי", "כי", "יראו", "המילדות", "את", "האלהים", "ויעש", "להם", "בתים", "רב", "ושמואל", "חד", "אמר", "בתי", "כהונה", "ולויה", "וחד", "אמר", "בתי", "מלכות", "מ\"ד", "בתי", "כהונה", "ולויה", "אהרן", "ומשה", "ומ\"ד", "בתי", "מלכות", "דוד", "נמי", "ממרים", "קאתי", "דכתיב", "(דברי", "הימים", "א", "ב,", "יט)", "ותמת", "עזובה", "(אשת", "כלב)", "ויקח", "לו", "כלב", "את", "אפרת", "ותלד", "לו", "את", "חור", "וכתיב", "(שמואל", "א", "יז,", "יב)", "ודוד", "בן", "איש", "אפרתי", "וגו'"]

def line (royal : Bool) : List Person := if royal then [«king-david»] else [«aaron», «moses»]
def reading (firstRoyal : Bool) (speaker : Person) := line (if speaker = «rav» then firstRoyal else !firstRoyal)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 12).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["ושמואל"]) else
  if p = «aaron» then decide ((words.drop 27).take 1 = ["אהרן"]) else
  if p = «moses» then decide ((words.drop 28).take 1 = ["ומשה"]) else
  if p = «king-david» then decide ((words.drop 32).take 1 = ["דוד"]) else
  if p = «miriam» then decide ((words.drop 34).take 1 = ["ממרים"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «king-david» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 14).take 5 = ["חד", "אמר", "בתי", "כהונה", "ולויה"] ∧
     (words.drop 19).take 4 = ["וחד", "אמר", "בתי", "מלכות"] ∧
     (words.drop 27).take 2 = ["אהרן", "ומשה"] ∧
     (words.drop 32).take 4 = ["דוד", "נמי", "ממרים", "קאתי"]) ∧
    (((«king-david» ∈ reading b «rav») ↔ («king-david» ∉ reading b «shmuel-(amora)»)) ∧ (reading b «rav» ++ reading b «shmuel-(amora)»).Nodup) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «king-david» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 12).take 4 = ["רב", "ושמואל", "חד", "אמר"] ∧
     (words.drop 30).take 3 = ["בתי", "מלכות", "דוד"]) ∧
    (reading b «rav» ≠ reading (!b) «rav» ∧ reading b «shmuel-(amora)» ≠ reading (!b) «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MidwifeHousesUnordered
