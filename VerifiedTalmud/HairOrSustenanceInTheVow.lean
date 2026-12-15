import VerifiedTalmud.Catalog
/-! 3a:5–6. Rav’s gloss on Rabbi Yehuda supplies the hair example. Joseph’s support of his family supplies the alternative. Before using context, keep both readings available. Restrict the two possible senses by the speaker holding his hair while making the declaration. -/
namespace Talmud.HairOrSustenanceInTheVow
open Catalog

def paragraph5 : List String := ["הריני", "מכלכל:", "ממאי", "דהדין", "כילכול", "שערו", "הוא", "כדתנן", "סיד", "ר'", "יהודה", "אומר", "כדי", "לסוד", "כילכול", "ואמר", "רב", "בת", "צידעא"]
def paragraph6 : List String := ["אימא", "מיזן", "עניי", "כדכתיב", "(בראשית", "מז,", "יב)", "ויכלכל", "יוסף", "את", "אביו", "ואת", "אחיו", "אמר", "שמואל", "הכא", "נמי", "שתפוס", "בשערו:"]

def words : List String := paragraph5 ++ paragraph6
inductive Sense where | hair | sustenance deriving DecidableEq
abbrev possible (holding : Bool) (s : Sense) := holding = false ∨ s = .hair

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["ר'", "יהודה"]) else
  if p = «rav» then decide ((words.drop 15).take 2 = ["ואמר", "רב"]) else
  if p = «joseph» then decide ((words.drop 27).take 1 = ["יוסף"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 32).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav» = true ∧
     inPassage «joseph» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 10 = ["ר'", "יהודה", "אומר", "כדי", "לסוד", "כילכול", "ואמר", "רב", "בת", "צידעא"] ∧
     (words.drop 26).take 6 = ["ויכלכל", "יוסף", "את", "אביו", "ואת", "אחיו"]) ∧
    (possible false .hair ∧ possible false .sustenance) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Sense) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav» = true ∧
     inPassage «joseph» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 6 = ["אמר", "שמואל", "הכא", "נמי", "שתפוס", "בשערו:"]) ∧
    (possible true s ↔ s = .hair) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HairOrSustenanceInTheVow
