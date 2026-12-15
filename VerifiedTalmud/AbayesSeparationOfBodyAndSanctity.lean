import VerifiedTalmud.Catalog
/-! 9b:17–19. Compare two hypotheses raised by Abaye about Avin’s question. When body and kind of sanctity both change, each single-factor test is positive. Treat a change of animal and a change of sanctity as independent variables. Leave the actual obligation unresolved. -/
namespace Talmud.AbayesSeparationOfBodyAndSanctity
open Catalog

def paragraph17 : List String := ["לישנא", "אחרינא", "בעי", "רבי", "אבין", "הפריש", "אשם", "להתכפר", "בו", "והומם", "וחללו", "על", "אחר", "והוסיף", "חומש", "נתכפרו", "באשם", "אחר", "וניתק", "זה", "לעולה", "מהו", "שיוסיף", "עליו", "חומש"]
def paragraph18 : List String := ["אמר", "אביי", "הדין", "קא", "מיבעיא", "ליה", "אי", "קדושה", "אחרת", "באותו", "הגוף", "קא", "מיבעיא", "ליה", "לא", "ניבעי", "ליה", "הומם", "אי", "גוף", "אחד", "באותה", "קדושה", "כו'"]
def paragraph19 : List String := ["וחללו", "על", "אחר", "מהו", "שיוסיף", "עליו", "חומש", "מי", "אמרי'", "באשם", "קמא", "הוא", "דמוסיף", "אבל", "בגוף", "אחד", "אע\"ג", "דקאים", "באותה", "קדושה", "[אין]", "מוסיף", "חומש"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev voices := [«rabbi-avin-(ravin)»,«abaye»]
abbrev renewed (bodyTest newBody newKind : Bool) := if bodyTest then newBody else newKind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 3).take 2 = ["רבי", "אבין"]) else
  if p = «abaye» then decide ((words.drop 26).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 3 = ["בעי", "רבי", "אבין"] ∧
     (words.drop 10).take 5 = ["וחללו", "על", "אחר", "והוסיף", "חומש"] ∧
     (words.drop 18).take 3 = ["וניתק", "זה", "לעולה"] ∧
     (words.drop 25).take 6 = ["אמר", "אביי", "הדין", "קא", "מיבעיא", "ליה"]) ∧
    (voices.Nodup ∧ renewed true true true = renewed false true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b k : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 32).take 4 = ["קדושה", "אחרת", "באותו", "הגוף"] ∧
     (words.drop 49).take 7 = ["וחללו", "על", "אחר", "מהו", "שיוסיף", "עליו", "חומש"]) ∧
    (renewed true b k ≠ renewed false b k ↔ b ≠ k) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases k <;> decide

end Talmud.AbayesSeparationOfBodyAndSanctity
