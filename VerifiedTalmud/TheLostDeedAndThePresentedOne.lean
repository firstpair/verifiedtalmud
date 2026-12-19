import VerifiedTalmud.Catalog
/-! 32a:7. The possessor claims he once had a valid deed and now presents a forgery. Rabba on 32b asks why he admitted that he could have maintained its authenticity. Treat that credibility argument as distinct from the document. Rav Yosef treats the admitted forgery as worthless. Compare only the disputed ground of proof, without assigning a final judgment about the underlying sale. -/
namespace Talmud.TheLostDeedAndThePresentedOne
open Catalog

def words : List String := ["ההוא", "דאמר", "לחבריה", "מאי", "בעית", "בהאי", "ארעא", "א\"ל", "מינך", "זבינתה", "והא", "שטרא"]

def context32bp1 : List String := ["אמר", "ליה", "שטרא", "זייפא", "הוא", "גחין", "לחיש", "ליה", "לרבה", "אין", "שטרא", "זייפא", "הוא", "מיהו", "שטרא", "מעליא", "הוה", "לי", "ואירכס", "ואמינא", "אינקיט", "האי", "בידאי", "כל", "דהו"]
def context32bp2 : List String := ["אמר", "רבה", "מה", "לו", "לשקר", "אי", "בעי", "אמר", "ליה", "שטרא", "מעליא", "הוא", "אמר", "ליה", "רב", "יוסף", "אמאי", "סמכת", "אהאי", "שטרא", "האי", "שטרא", "חספא", "בעלמא", "הוא"]
def supported (genuine alternative accepts : Bool) := genuine || (alternative && accepts)
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context32bp1.drop 8).take 1 = ["לרבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context32bp2.drop 14).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (alternative : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 4 = ["מאי", "בעית", "בהאי", "ארעא"] ∧
     (words.drop 8).take 4 = ["מינך", "זבינתה", "והא", "שטרא"]) ∧
    (((context32bp1.drop 9).take 10 = ["אין", "שטרא", "זייפא", "הוא", "מיהו", "שטרא", "מעליא", "הוה", "לי", "ואירכס"] ∧ (context32bp2.drop 2).take 10 = ["מה", "לו", "לשקר", "אי", "בעי", "אמר", "ליה", "שטרא", "מעליא", "הוא"]) ∧ (supported false alternative true = true ↔ alternative = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases alternative <;> decide

theorem consequence (real other : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 4 = ["מינך", "זבינתה", "והא", "שטרא"]) ∧
    (((context32bp1.drop 9).take 10 = ["אין", "שטרא", "זייפא", "הוא", "מיהו", "שטרא", "מעליא", "הוה", "לי", "ואירכס"] ∧ (context32bp2.drop 20).take 5 = ["האי", "שטרא", "חספא", "בעלמא", "הוא"]) ∧ (supported real other true ≠ supported real other false ↔ real = false ∧ other = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases real <;> cases other <;> decide

end Talmud.TheLostDeedAndThePresentedOne
