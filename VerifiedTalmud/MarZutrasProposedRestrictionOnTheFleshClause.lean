import VerifiedTalmud.Catalog
/-! 41a:23–24. The response contrasts eating and benefit. The phrase naming the flesh appears twice as the discussion tests a reading confined to benefit. Fix the case of slaughter after judgment. The continuation on 41b proposes narrowing the general prohibition to a special subcase. This represents the challenge before the reply. -/
namespace Talmud.MarZutrasProposedRestrictionOnTheFleshClause
open Catalog

def paragraph23 : List String := ["אמרי", "הני", "מילי", "היכא", "דנפיק", "ליה", "איסור", "אכילה", "ואיסור", "הנאה", "מקרא", "מלא", "יאכל", "אבל", "הכא", "דאיסור", "אכילה", "מסקל", "יסקל", "נפקא", "אי", "סלקא", "דעתך", "האי", "לא", "יאכל", "את", "בשרו", "איסור", "הנאה", "הוא", "נכתוב", "רחמנא", "לא", "יהנה", "אי", "נמי", "לא", "יאכל", "את", "בשרו", "למה", "לי", "דאף", "על", "גב", "דעבדיה", "כעין", "בשר", "דשחטיה", "אסור"]
def paragraph24 : List String := ["מתקיף", "לה", "מר", "זוטרא", "אימא", "הני", "מילי"]

def words : List String := paragraph23 ++ paragraph24
abbrev proposed143 (ordinaryCase exceptionalCase : Bool) := ordinaryCase && exceptionalCase

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 53).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     (words.drop 6).take 4 = ["איסור", "אכילה", "ואיסור", "הנאה"] ∧
     (words.drop 37).take 6 = ["לא", "יאכל", "את", "בשרו", "למה", "לי"]) ∧
    ((paragraph23.filter (· == "בשרו")).length = 2 ∧ (paragraph23.filter (· == "הנאה")).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 43).take 8 = ["דאף", "על", "גב", "דעבדיה", "כעין", "בשר", "דשחטיה", "אסור"] ∧
     (words.drop 51).take 7 = ["מתקיף", "לה", "מר", "זוטרא", "אימא", "הני", "מילי"]) ∧
    (proposed143 true e ≠ true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MarZutrasProposedRestrictionOnTheFleshClause
