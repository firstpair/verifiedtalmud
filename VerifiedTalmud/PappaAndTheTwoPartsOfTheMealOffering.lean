import VerifiedTalmud.Catalog
/-! 100a:10–11. In a numerical partition with no waste, two positive portions summing to the original measure occur just when the handful is nonzero and smaller than the whole. This models the division before the next objection. If only the handful is accounted for and none of the remainder may be eaten, the unallocated quantity equals the remainder. No positive amount is left only if the handful exhausts the offering. The reported objection concerns its disposition. -/
namespace Talmud.PappaAndTheTwoPartsOfTheMealOffering
open Catalog

def paragraph10 : List String := ["נותנין", "עליהם", "חומרי", "וכו':", "למאי", "הלכתא", "אמר", "רב", "פפא", "למנחתם", "נקמצת", "כמנחת", "ישראל", "ואינה", "נאכלת", "כמנחת", "כהנים", "הא", "כיצד", "הקומץ", "קרב", "בעצמו", "והשירים", "קריבין", "בעצמן"]
def paragraph11 : List String := ["איקרי", "כאן", "כל", "שממנו", "לאישים", "הרי", "הוא", "בבל", "תקטירו"]

def words : List String := paragraph10 ++ paragraph11
def remainder (total handful : Nat) := total-handful

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 7).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (n h : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 19).take 6 = ["הקומץ", "קרב", "בעצמו", "והשירים", "קריבין", "בעצמן"] ∧
     (words.drop 10).take 3 = ["נקמצת", "כמנחת", "ישראל"]) ∧
    ((0 < h ∧ 0 < remainder n h ∧ h+remainder n h = n) ↔ 0 < h ∧ h < n) := by
  refine ⟨by decide, ?_⟩
  unfold remainder
  omega

theorem consequence (h n : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 4 = ["ואינה", "נאכלת", "כמנחת", "כהנים"] ∧
     (words.drop 22).take 3 = ["והשירים", "קריבין", "בעצמן"] ∧
     (words.drop 30).take 4 = ["הרי", "הוא", "בבל", "תקטירו"]) ∧
    (h ≤ n → (remainder n h = 0 ↔ h = n)) := by
  refine ⟨by decide, ?_⟩
  unfold remainder
  omega

end Talmud.PappaAndTheTwoPartsOfTheMealOffering
