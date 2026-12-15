import VerifiedTalmud.Catalog
/-! 24b:20. Compare the spelling in the supplied text only. No historical derivation is assumed. Check dalet and nun in the first and fourth positions. This partial correspondence leaves the other letters unexplained. -/
namespace Talmud.ThePersianTermAndRachelsWords
open Catalog

def words : List String := ["רב", "אשי", "אמר", "כמאן", "קרו", "פרסאי", "לנידה", "דשתנא", "מהכא", "(בראשית", "לא,", "לה)", "כי", "דרך", "נשים", "לי"]

abbrev headLetter (w : String) := w.toList.head?
abbrev pairOfInitials := [headLetter words[13]!, headLetter words[14]!]

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 4 = ["קרו", "פרסאי", "לנידה", "דשתנא"] ∧
     (words.drop 12).take 4 = ["כי", "דרך", "נשים", "לי"]) ∧
    (words[7]! = "דשתנא" ∧ words[13]! = "דרך" ∧ headLetter words[7]! = headLetter words[13]!) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 13).take 3 = ["דרך", "נשים", "לי"]) ∧
    (words[14]! = "נשים" ∧ pairOfInitials = [words[7]!.toList[0]?, words[7]!.toList[3]?]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePersianTermAndRachelsWords
