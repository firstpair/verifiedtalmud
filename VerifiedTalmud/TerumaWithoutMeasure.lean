import VerifiedTalmud.Catalog
/-! 77b:4–5. No measure. No teruma after. -/
namespace Talmud.TerumaWithoutMeasure
open Catalog

def paragraph4 : List String := ["או", "כלך", "לדרך", "זו", "נאמר", "כאן", "תרומה", "ונאמר", "בבכורים", "(במדבר", "יח,", "כד)", "תרומה", "מה", "להלן", "אין", "לה", "שיעור", "אף", "כאן", "אין", "לה", "שיעור"]
def paragraph5 : List String := ["נראה", "למי", "דומה", "דנין", "תרומה", "שאין", "אחריה", "תרומה", "מתרומה", "שאין", "אחריה", "תרומה", "ואל", "יוכיח", "בכורים", "שיש", "אחריהן", "תרומה"]

def words : List String := paragraph4 ++ paragraph5
abbrev measure5469 : Bool := false

theorem textualCase  :
    ((words.drop 13).take 10 = ["מה", "להלן", "אין", "לה", "שיעור", "אף", "כאן", "אין", "לה", "שיעור"]) ∧
    (measure5469 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 9 = ["דנין", "תרומה", "שאין", "אחריה", "תרומה", "מתרומה", "שאין", "אחריה", "תרומה"]) ∧
    (measure5469 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TerumaWithoutMeasure
