import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 89a:23. Follow each כגון to the first word of its example. Jonah illustrates withholding one’s own prophecy. The second illustration, about disregarding a prophet, begins on 89b. A cut after 89a leaves the second marker in final position. Joining the next paragraph fills precisely this missing slot without changing the first example. -/
namespace Talmud.JonahAndTheNextExample
open Catalog

def words : List String := ["הכובש", "את", "נבואתו", "כגון", "יונה", "בן", "אמיתי", "והמוותר", "על", "דברי", "נביא", "כגון"]
def context89bp1 : List String := ["חבריה", "דמיכה", "דכתיב", "(מלכים", "א", "כ,", "לה)", "ואיש", "אחד", "מבני", "הנביאים", "אמר", "אל", "רעהו", "בדבר", "ה'", "הכני", "נא", "וימאן", "האיש", "להכותו", "וכתיב", "(מלכים", "א", "כ,", "לו)", "ויאמר", "לו", "יען", "אשר", "לא", "שמעת", "[וגו']"]


def name := (words.drop 4).take 3
def joined := words ++ context89bp1
def exampleAfter (n : Nat) := joined[n+1]?

def inPassage (p : Person) : Bool :=
  if p = «jonah» then decide ((words.drop 4).take 1 = ["יונה"]) else
  if p = «amittai-father-of-jonah» then decide ((words.drop 5).take 2 = ["בן", "אמיתי"]) else
  false

theorem twoExamples :
    (inPassage «jonah» = true ∧
     inPassage «amittai-father-of-jonah» = true ∧
     (context89bp1.drop 0).take 2 = ["חבריה", "דמיכה"] ∧
     (words.drop 0).take 12 = ["הכובש", "את", "נבואתו", "כגון", "יונה", "בן", "אמיתי", "והמוותר", "על", "דברי", "נביא", "כגון"]) ∧
    (words.count "כגון" = 2 ∧ exampleAfter 3 = some "יונה" ∧ exampleAfter 11 = some "חבריה" ∧ name = ["יונה","בן","אמיתי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem folioBoundary :
    (inPassage «jonah» = true ∧
     inPassage «amittai-father-of-jonah» = true ∧
     (context89bp1.drop 0).take 2 = ["חבריה", "דמיכה"] ∧
     (words.drop 3).take 4 = ["כגון", "יונה", "בן", "אמיתי"] ∧
     (words.drop 7).take 5 = ["והמוותר", "על", "דברי", "נביא", "כגון"]) ∧
    (words[4]? = exampleAfter 3 ∧ words[12]? = none ∧ exampleAfter 11 ≠ none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JonahAndTheNextExample
