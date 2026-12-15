import VerifiedTalmud.Catalog
/-! 6b:11–12. In the proposed countermodel milk alone permits benefit, whereas the mixture forbids it. Liability for cooking supplies an additional rule even allowing benefit. The argument does not decide the permissibility of milk alone. -/
namespace Talmud.IndependentReasonsForTheMilkProhibition
open Catalog

def paragraph11 : List String := ["וחלב", "דבהמה", "טהורה", "מנלן", "דשרי", "אילימא", "מדאסר", "רחמנא", "בשר", "בחלב", "הא", "לחודיה", "שרי", "ואימא", "חלב", "לחודיה", "אסור", "באכילה", "ומותר", "בהנאה", "בשר", "בחלב", "בהנאה", "נמי", "אסור"]
def paragraph12 : List String := ["ולר\"ש", "דשרי", "בהנאה", "משכחת", "לה", "למילקי", "על", "בישוליה"]

def words : List String := paragraph11 ++ paragraph12
abbrev addsRule (benefitForbidden cookingLiability : Bool) := benefitForbidden || cookingLiability

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 25).take 1 = ["ולר\"ש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 7 = ["ואימא", "חלב", "לחודיה", "אסור", "באכילה", "ומותר", "בהנאה"] ∧
     (words.drop 20).take 5 = ["בשר", "בחלב", "בהנאה", "נמי", "אסור"]) ∧
    (addsRule true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 25).take 8 = ["ולר\"ש", "דשרי", "בהנאה", "משכחת", "לה", "למילקי", "על", "בישוליה"]) ∧
    (addsRule false true = true ∧ addsRule false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IndependentReasonsForTheMilkProhibition
