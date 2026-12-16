import VerifiedTalmud.Catalog
/-! 13b:12. Measure the two margins and the corresponding winding lengths in the same units. Separate satisfaction implies the sum bound and the exact allocation attains it. Moving a positive amount from the back to the front preserves the total but violates the independent outer winding condition. -/
namespace Talmud.MarginsOfTheCombinedScroll
open Catalog

def words : List String := ["תנו", "רבנן", "הרוצה", "לדבק", "תורה", "נביאים", "וכתובים", "כאחד", "מדבק", "ועושה", "בראשו", "כדי", "לגול", "עמוד", "ובסופו", "כדי", "לגול", "היקף", "ומסיים", "מלמטה", "ומתחיל", "מלמעלה"]

abbrev enough151 (front back pole roll : Nat) := pole ≤ front ∧ roll ≤ back

theorem textualCase (a b p r : Nat) :
    ((words.drop 2).take 6 = ["הרוצה", "לדבק", "תורה", "נביאים", "וכתובים", "כאחד"] ∧
     (words.drop 10).take 8 = ["בראשו", "כדי", "לגול", "עמוד", "ובסופו", "כדי", "לגול", "היקף"]) ∧
    (enough151 p r p r ∧ (enough151 a b p r → p+r ≤ a+b)) := by
  refine ⟨by decide, ?_⟩
  unfold enough151; omega

theorem consequence (p r n : Nat) :
    ((words.drop 10).take 8 = ["בראשו", "כדי", "לגול", "עמוד", "ובסופו", "כדי", "לגול", "היקף"]) ∧
    (0 < n → n ≤ r → (p+n)+(r-n) = p+r ∧ ¬ enough151 (p+n) (r-n) p r) := by
  refine ⟨by decide, ?_⟩
  unfold enough151; omega

end Talmud.MarginsOfTheCombinedScroll
