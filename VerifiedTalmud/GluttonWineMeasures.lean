import VerifiedTalmud.Catalog
/-! 70a:2. Count in half log units. The first opinion requires one unit and Rabbi Yose two. Compare the wine thresholds only, in half log units. The meat measures are not converted. -/
namespace Talmud.GluttonWineMeasures
open Catalog

def words : List String := ["מתני׳", "מאימתי", "חייב", "משיאכל", "תרטימר", "בשר", "וישתה", "חצי", "לוג", "יין", "האיטלקי", "ר'", "יוסי", "אומר", "מנה", "בשר", "ולוג", "יין"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 1 = ["יוסי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 3 = ["חצי", "לוג", "יין"] ∧
     (words.drop 16).take 2 = ["ולוג", "יין"]) ∧
    (a = 1 → b = 2 → b = 2*a) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 7 = ["משיאכל", "תרטימר", "בשר", "וישתה", "חצי", "לוג", "יין"]) ∧
    (2 ≤ w → 1 ≤ w) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GluttonWineMeasures
