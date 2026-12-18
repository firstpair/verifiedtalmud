import VerifiedTalmud.Catalog
/-! 20a:21–24. Why salt the limbs rather than the blood: the list continues on the next page. Neither applies to blood, so the limbs are the closer case. -/
namespace Talmud.LimbsLikeTheMealOffering
open Catalog

def paragraph21 : List String := ["אמר", "מר", "מעל", "מנחתך", "ולא", "מעל", "דמך", "ואימא", "מעל", "מנחתך", "ולא", "מעל", "איבריך"]
def paragraph22 : List String := ["מסתברא", "אברים", "הוה", "ליה", "לרבויי", "שכן", "(אשב\"נ", "טמ\"א", "סימן)"]
def paragraph23 : List String := ["אחרים", "באין", "חובה", "לה", "כמותה", "אישים", "כמותה", "בחוץ", "כמותה", "נותר", "כמותה"]
def paragraph24 : List String := ["טומאה", "כמותה", "מעילה", "כמותה"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev shared2360 : List String := ["others required","fire offering","outside","leftover","impurity","misuse"]

theorem textualCase  :
    ((words.drop 22).take 11 = ["אחרים", "באין", "חובה", "לה", "כמותה", "אישים", "כמותה", "בחוץ", "כמותה", "נותר", "כמותה"]) ∧
    (shared2360.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 4 = ["טומאה", "כמותה", "מעילה", "כמותה"]) ∧
    (shared2360.contains "impurity" = true ∧ shared2360.contains "misuse" = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimbsLikeTheMealOffering
