import VerifiedTalmud.Catalog
/-! 9b:7–8. Cases are 0 the blemished and redeemed animal, 1 atonement through another. If the question is another sanctity in the same body, the blemish case is superfluous; if one body in the same sanctity, the atonement case is. Rabbi Avin raises one dilemma out of the anticipated answer to another, so where one dilemma is stated two are being asked. -/
namespace Talmud.AvinOneDilemmaWithinAnother
open Catalog

def paragraph7 : List String := ["אמר", "אביי", "הי", "קא", "מיבעיא", "ליה", "קדושה", "אחרת", "באותו", "הגוף", "לא", "ניבעי", "הומם", "וחללו", "באחר", "אי", "גוף", "אחד", "באותה", "קדושה", "לא", "ניבעי", "נתכפר", "באשם", "אחר"]
def paragraph8 : List String := ["ורבי", "אבין", "חדא", "מגו", "חדא", "קא", "מיבעיא", "ליה", "הומם", "וחללו", "על", "אחר", "מהו", "שיחזור", "וימיר", "מי", "אמרינן", "באשם", "ראשון", "הוא", "דאין", "חוזר", "וממיר", "אבל", "בגוף", "אחד", "אע\"ג", "דקדיש", "אותה", "קדושה", "חוזר", "וממיר", "או", "דלמא", "כל", "באותה", "קדושה", "אין", "חוזר", "וממיר"]

def words : List String := paragraph7 ++ paragraph8
abbrev caseNotNeeded (otherSanctitySameBody : Bool) : Nat := if otherSanctitySameBody then 0 else 1
abbrev dilemmasRaised (oneWithinOther : Bool) (asked : Nat) : Nat := if oneWithinOther then asked + 1 else asked

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 25).take 2 = ["ורבי", "אבין"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 6).take 9 = ["קדושה", "אחרת", "באותו", "הגוף", "לא", "ניבעי", "הומם", "וחללו", "באחר"]) ∧
    (caseNotNeeded true = 0 ∧ caseNotNeeded false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 27).take 6 = ["חדא", "מגו", "חדא", "קא", "מיבעיא", "ליה"]) ∧
    (dilemmasRaised true 1 = 2 ∧ dilemmasRaised false 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AvinOneDilemmaWithinAnother
