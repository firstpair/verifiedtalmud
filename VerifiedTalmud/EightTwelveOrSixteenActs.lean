import VerifiedTalmud.Catalog
/-! 2b:15–16. The mishna has four cases inside and four outside; the arguments give the number of actors counted in each case. Counting one actor per case gives eight; Rav Mattana counts two actors in each of the outer four cases (giver and receiver), which gives twelve. Abaye answers that by that reasoning the inner cases also involve two actors each, so there would be sixteen. -/
namespace Talmud.EightTwelveOrSixteenActs
open Catalog

def paragraph15 : List String := ["א\"ל", "רב", "מתנה", "לאביי", "הא", "תמני", "הויין", "תרתי", "סרי", "הויין"]
def paragraph16 : List String := ["וליטעמיך", "שיתסרי", "הויין"]

def words : List String := paragraph15 ++ paragraph16
abbrev actsCounted (actorsInside actorsOutside : Nat) : Nat := 4 * actorsInside + 4 * actorsOutside

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 1).take 3 = ["רב", "מתנה", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 2).take 2 = ["מתנה", "לאביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-matenah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 6 = ["הא", "תמני", "הויין", "תרתי", "סרי", "הויין"]) ∧
    (actsCounted 1 1 = 8 ∧ actsCounted 1 2 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-matenah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 3 = ["וליטעמיך", "שיתסרי", "הויין"]) ∧
    (actsCounted 2 2 = 16) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EightTwelveOrSixteenActs
