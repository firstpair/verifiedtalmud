import VerifiedTalmud.Catalog
/-! 22b:7–9. The Mishnah allows one assessment and the teaching forbids it. The second flag marks an assessment that reaches into a second set of lashes. A full set is thirty-nine and lashes are given in threes. Forty-one leaves two over, forty-two leaves three. -/
namespace Talmud.FortyOneOrFortyTwoLashes
open Catalog

def paragraph7 : List String := ["מתני׳", "עבר", "עבירה", "שיש", "בה", "שני", "לאוין", "אמדוהו", "אומד", "אחד", "לוקה", "ופטור", "ואם", "לאו", "לוקה", "ומתרפא", "וחוזר", "ולוקה:"]
def paragraph8 : List String := ["גמ׳", "והתניא", "אין", "אומדין", "אומד", "אחד", "לשני", "לאוין"]
def paragraph9 : List String := ["אמר", "רב", "ששת", "לא", "קשיא", "הא", "דאמדוהו", "לארבעים", "וחדא", "הא", "דאמדוהו", "לארבעים", "ותרתי:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev reachesSecondSet (assessed : Nat) : Prop := 3 ≤ assessed - 39
abbrev oneAssessmentServes (twoProhibitions secondSetReached : Bool) := !twoProhibitions || secondSetReached

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 26).take 8 = ["אמר", "רב", "ששת", "לא", "קשיא", "הא", "דאמדוהו", "לארבעים"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 20).take 6 = ["אין", "אומדין", "אומד", "אחד", "לשני", "לאוין"]) ∧
    (oneAssessmentServes true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 31).take 7 = ["הא", "דאמדוהו", "לארבעים", "וחדא", "הא", "דאמדוהו", "לארבעים"]) ∧
    (¬ reachesSecondSet 41 ∧ reachesSecondSet 42) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FortyOneOrFortyTwoLashes
