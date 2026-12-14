import VerifiedTalmud.Catalog
/-! 14b:13. Measure in handbreadths. The width may be any positive amount. Rabbi Ḥiyya allows even a thread’s width. Natural-number units are a simplification. -/
namespace Talmud.SidePostDimensions
open Catalog

def words : List String := ["הכי", "קאמר", "אותן", "לחיין", "שנחלקו", "בהן", "ר'", "אליעזר", "וחכמים", "גובהן", "עשרה", "טפחים", "ורוחבן", "ועוביין", "כל", "שהוא", "וכמה", "כל", "שהוא", "תני", "רבי", "חייא", "אפילו", "כחוט", "הסרבל"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 1 = ["אליעזר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 21).take 1 = ["חייא"]) else
  false

theorem textualCase (h w : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 9).take 7 = ["גובהן", "עשרה", "טפחים", "ורוחבן", "ועוביין", "כל", "שהוא"]) ∧
    (h = 10 → 0 < w → h < h + w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h w : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 19).take 6 = ["תני", "רבי", "חייא", "אפילו", "כחוט", "הסרבל"]) ∧
    (h = 10 → 0 < w → 11 ≤ h + w) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SidePostDimensions
