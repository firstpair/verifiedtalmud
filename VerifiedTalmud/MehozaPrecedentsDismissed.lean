import VerifiedTalmud.Catalog
/-! 58a:3–4. Count one amoraic tradition and one baraita, as the report in Pumbedita lists them. A true flag marks a town whose people are learned. This encodes the reply Rava reports and its rejection for Tiberias and Nehardea, not the final ruling. -/
namespace Talmud.MehozaPrecedentsDismissed
open Catalog

def paragraph3 : List String := ["אמר", "רבא", "כי", "אתאי", "לפומבדיתא", "אקפן", "נחמני", "שמעתתא", "ומתניתא", "דאסיר"]
def paragraph4 : List String := ["שמעתתא", "דההוא", "עובדא", "דהוה", "בנהרדעא", "ואסר", "שמואל", "בטבריא", "ואסר", "רבי", "יוחנן", "ואמרי", "ליה", "לפי", "שאינן", "בני", "תורה", "ואמר", "לי", "טבריא", "ונהרדעא", "אינן", "בני", "תורה", "דמחוזא", "בני", "תורה"]

def words : List String := paragraph3 ++ paragraph4
abbrev strictOnly (townLearned : Bool) := !townLearned

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 1 = ["שמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 3 = ["שמעתתא", "ומתניתא", "דאסיר"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 6 = ["ואסר", "שמואל", "בטבריא", "ואסר", "רבי", "יוחנן"] ∧
     (words.drop 23).take 4 = ["לפי", "שאינן", "בני", "תורה"]) ∧
    (strictOnly l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MehozaPrecedentsDismissed
