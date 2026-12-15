import VerifiedTalmud.Catalog
/-! 18b:10–11. Model the two inferences about the writer’s instruction, holding other conditions for return fixed. A delayed return on instruction is the disputed inference. The immediate reading serves as a counterexample to necessity. -/
namespace Talmud.ZeirasImmediateReturnCounterreading
open Catalog

def paragraph10 : List String := ["בשלמא", "רבה", "לא", "אמר", "כר'", "זירא", "מתניתין", "אלימא", "ליה", "לאקשויי", "אלא", "רבי", "זירא", "מ\"ט", "לא", "אמר", "כרבה"]
def paragraph11 : List String := ["אמר", "לך", "מי", "קא", "תני", "הא", "אמר", "תנו", "נותנין", "ואפי'", "לזמן", "מרובה", "דלמא", "הא", "אמר", "תנו", "נותנין", "ולעולם", "כדקיימא", "לן", "לאלתר"]

def words : List String := paragraph10 ++ paragraph11
abbrev disputants := [«rabbah-b-nachmani»,«rav-zera»]
abbrev give (broad instructed immediate : Bool) := instructed && (immediate || broad)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rav-zera» then decide ((words.drop 11).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 2 = ["בשלמא", "רבה"] ∧
     (words.drop 10).take 3 = ["אלא", "רבי", "זירא"] ∧
     (words.drop 29).take 9 = ["דלמא", "הא", "אמר", "תנו", "נותנין", "ולעולם", "כדקיימא", "לן", "לאלתר"]) ∧
    (disputants.Nodup ∧ give b true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (i t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 26).take 3 = ["ואפי'", "לזמן", "מרובה"] ∧
     (words.drop 34).take 4 = ["ולעולם", "כדקיימא", "לן", "לאלתר"]) ∧
    (give true i t ≠ give false i t ↔ i = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases t <;> decide

end Talmud.ZeirasImmediateReturnCounterreading
