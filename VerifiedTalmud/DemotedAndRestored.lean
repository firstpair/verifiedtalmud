import VerifiedTalmud.Catalog
/-! 32a:3–4. Combine. The flag says whether already demoted. -/
namespace Talmud.DemotedAndRestored
open Catalog

def paragraph3 : List String := ["ואתו", "בי", "תרי", "ואמרי", "דבן", "גרושה", "וחלוצה", "הוא", "ואחתיניה", "ואתא", "עד", "אחד", "ואמר", "דכהן", "הוא", "ודכולי", "עלמא", "מצטרפין", "עדות"]
def paragraph4 : List String := ["והכא", "במיחש", "לזילותא", "דבי", "דינא", "קא", "מיפלגי", "ר'", "אלעזר", "סבר", "כיון", "דאחתיניה", "לא", "מסקינן", "ליה", "חיישינן", "לזילותא", "דבי", "דינא", "ורשב\"ג", "סבר", "אנן", "אחתיניה", "ואנן", "מסקינן", "ליה", "ולזילותא", "דבי", "דינא", "לא", "חיישינן"]

def words : List String := paragraph3 ++ paragraph4
abbrev concern4035 (demoted : Bool) : Bool := demoted

theorem textualCase  :
    ((words.drop 8).take 7 = ["ואחתיניה", "ואתא", "עד", "אחד", "ואמר", "דכהן", "הוא"]) ∧
    (concern4035 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 4 = ["חיישינן", "לזילותא", "דבי", "דינא"]) ∧
    (concern4035 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DemotedAndRestored
