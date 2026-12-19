import VerifiedTalmud.Catalog
/-! 53a:15. The objection juxtaposes valid betrothal with teruma and an expression of holiness to God. If the predicate directly described the gift, the lexical test would apply. The verse directly describes Israel, leaving an argument from the analogy for the next page. Under a direct-reference test the wording alone cannot supply the missing subject. -/
namespace Talmud.TerumaAndTheSubjectOfHoliness
open Catalog

def words : List String := ["והרי", "תרומה", "דכתיב", "(ירמיהו", "ב,", "ג)", "קדש", "ישראל", "לה'", "ראשית", "תבואתו", "ותנן", "המקדש", "בתרומה", "מקודשת", "ההוא", "בישראל", "כתיב"]

def evidence (describesGift saysToGod : Bool) := describesGift && saysToGod

theorem textualCase  :
    ((words.drop 6).take 5 = ["קדש", "ישראל", "לה'", "ראשית", "תבואתו"] ∧
     (words.drop 12).take 3 = ["המקדש", "בתרומה", "מקודשת"]) ∧
    (evidence true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (phrase : Bool) :
    ((words.drop 15).take 3 = ["ההוא", "בישראל", "כתיב"]) ∧
    (evidence false phrase = false) := by
  refine ⟨by decide, ?_⟩
  cases phrase <;> decide

end Talmud.TerumaAndTheSubjectOfHoliness
