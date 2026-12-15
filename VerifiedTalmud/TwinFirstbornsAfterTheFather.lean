import VerifiedTalmud.Catalog
/-! 48a:3–4. First flag: the father died after the thirtieth day; second: the sons divided the estate. After thirty days the debt was already liened on the property, so dividing could not free them. Number of brothers holding shares; with two or more, each can push the priest off to the other. -/
namespace Talmud.TwinFirstbornsAfterTheFather
open Catalog

def paragraph3 : List String := ["גמ׳", "דמית", "האב", "אימת", "אילימא", "דמית", "לאחר", "ל'", "יום", "בהא", "אמר", "ר\"מ", "כי", "חלקו", "פטורין", "והא", "אשתעבדן", "להו", "לנכסי"]
def paragraph4 : List String := ["אלא", "דמית", "בתוך", "ל'", "יום", "מ\"ש", "כי", "חלקו", "דאזיל", "לגבי", "האי", "ומדחי", "ליה", "דאזיל", "לגבי", "האי", "ומדחי", "ליה", "כי", "לא", "חלקו", "נמי", "ליזיל", "לגבי", "האי", "ולידחייה", "וליזיל", "לגבי", "האי", "ולידחייה"]

def words : List String := paragraph3 ++ paragraph4
abbrev priestCollects (diedAfter30 divided : Bool) : Bool := diedAfter30 || !divided
abbrev pushedAway (brothers : Nat) : Bool := decide (2 ≤ brothers)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 11).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 10 = ["דמית", "לאחר", "ל'", "יום", "בהא", "אמר", "ר\"מ", "כי", "חלקו", "פטורין"]) ∧
    (priestCollects true d = true ∧ priestCollects false true = false ∧ priestCollects false false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 27).take 5 = ["דאזיל", "לגבי", "האי", "ומדחי", "ליה"]) ∧
    (pushedAway 2 = true ∧ pushedAway 1 = false ∧ pushedAway 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwinFirstbornsAfterTheFather
