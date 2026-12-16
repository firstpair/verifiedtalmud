import VerifiedTalmud.Catalog
/-! 51a:1. On the proposed explanation of Rabban Gamliel, the effect is already present, so a second bill cannot add it again. Under the same legal rule for both bills, either both lack efficacy or the first suffices. This is the explanation being tested. -/
namespace Talmud.WhyTheSecondGetAddsNothing
open Catalog

def words : List String := ["מ\"ט", "דר\"ג", "דמספקא", "ליה", "גט", "אי", "דחי", "אי", "לא", "דחי", "מאמר", "אי", "קני", "אי", "לא", "קני", "גט", "אי", "דחי", "אי", "לא", "דחי", "אי", "קמא", "דחי", "בתרא", "מאי", "קעביד", "אי", "קמא", "לא", "דחי", "בתרא", "נמי", "לא", "דחי"]

abbrev displaced319 (effective already : Bool) := already || effective

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 1).take 1 = ["דר\"ג"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 10 = ["מ\"ט", "דר\"ג", "דמספקא", "ליה", "גט", "אי", "דחי", "אי", "לא", "דחי"] ∧
     (words.drop 22).take 6 = ["אי", "קמא", "דחי", "בתרא", "מאי", "קעביד"]) ∧
    (displaced319 e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 28).take 8 = ["אי", "קמא", "לא", "דחי", "בתרא", "נמי", "לא", "דחי"]) ∧
    (displaced319 e (displaced319 e false) = displaced319 e false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WhyTheSecondGetAddsNothing
