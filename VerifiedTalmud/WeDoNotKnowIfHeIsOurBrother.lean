import VerifiedTalmud.Catalog
/-! 135a:9–10. The first flag marks brothers who know, the second that he is in fact their brother. Brothers who say “we do not know” need not give him a share. The first flag marks a definite claim of a hundred dinars, the second a defendant who answers “I do not know”. Rava infers that such a defendant is exempt. -/
namespace Talmud.WeDoNotKnowIfHeIsOurBrother
open Catalog

def paragraph9 : List String := ["לא", "צריכא", "דקא", "אמרי", "אין", "אנו", "יודעין"]
def paragraph10 : List String := ["אמר", "רבא", "זאת", "אומרת", "מנה", "לי", "בידך", "והלה", "אומר", "איני", "יודע", "פטור"]

def words : List String := paragraph9 ++ paragraph10
abbrev mustShare (brothersKnow heIsBrother : Bool) : Bool := brothersKnow && heIsBrother
abbrev liable (certainClaim answersDontKnow : Bool) : Bool := certainClaim && !answersDontKnow

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["לא", "צריכא", "דקא", "אמרי", "אין", "אנו", "יודעין"]) ∧
    (mustShare false b = false ∧ mustShare true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 8 = ["מנה", "לי", "בידך", "והלה", "אומר", "איני", "יודע", "פטור"]) ∧
    (liable c true = false ∧ liable true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WeDoNotKnowIfHeIsOurBrother
