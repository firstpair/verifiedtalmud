import VerifiedTalmud.Catalog
/-! 9b:10–11. Ravina raises the problem of accumulated fractions. Starting from six pairs of full and short months, a nonnegative correction leaves the four-day shift intact exactly when it adds whole weeks. A regular four-day shift need not describe every year. Among adjustments of at most six days the resulting weekday shift uniquely determines the adjustment. -/
namespace Talmud.RavinaAndTheOccasionalExtraDay
open Catalog

def paragraph10 : List String := ["א\"ל", "רב", "אדא", "בר", "אהבה", "לרבא", "אחרים", "מנינא", "אתא", "לאשמועינן", "הא", "קמ\"ל", "דלא", "בעינן", "מצוה", "לקדש", "ע\"פ", "הראיה"]
def paragraph11 : List String := ["מתקיף", "לה", "רבינא", "והאיכא", "יומא", "דשעי", "ויומא", "דתלתין", "שני", "כיון", "דליתיה", "בכל", "שתא", "לא", "קא", "חשיב"]

def words : List String := paragraph10 ++ paragraph11
def shift (days : Nat) := days % 7

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["לרבא"]) else
  if p = «ravina-(i)» then decide ((words.drop 20).take 1 = ["רבינא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 5 = ["לרבא", "אחרים", "מנינא", "אתא", "לאשמועינן"] ∧
     (words.drop 18).take 3 = ["מתקיף", "לה", "רבינא"] ∧
     (words.drop 22).take 2 = ["יומא", "דשעי"]) ∧
    (shift (6 * (30 + 29) + d) = 4 ↔ d % 7 = 0) := by
  refine ⟨by decide, ?_⟩
  unfold shift; omega

theorem consequence (a b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 22).take 5 = ["יומא", "דשעי", "ויומא", "דתלתין", "שני"] ∧
     (words.drop 27).take 7 = ["כיון", "דליתיה", "בכל", "שתא", "לא", "קא", "חשיב"]) ∧
    (a < 7 → b < 7 → (shift (354 + a) = shift (354 + b) ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  unfold shift; omega

end Talmud.RavinaAndTheOccasionalExtraDay
