import VerifiedTalmud.Catalog
/-! 11b:1. The first answer reads the loss as a loss from a single pinch. Represent a pinch by a positive number of subdivisions, allowing partial loss. Rabbi Shimon’s attribution is parenthesized in the text. The alternative resolution keeps one pinch as the threshold alongside a meal offering and the full measure when offered independently. -/
namespace Talmud.APinchAndAFullMeasure
open Catalog

def words : List String := ["והתניא", "(ר'", "שמעון", "אומר)", "קומץ", "ולבונה", "שחסר", "כל", "שהוא", "פסול", "תני", "קורט", "לבונה", "שחסר", "כל", "שהוא", "פסול", "ואיבעית", "אימא", "כאן", "בלבונה", "הבאה", "עם", "המנחה", "כאן", "בלבונה", "הבאה", "בפני", "עצמה"]

abbrev sufficient1890 (remaining threshold : Nat) := threshold ≤ remaining

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 3 = ["(ר'", "שמעון", "אומר)"]) else
  false

theorem textualCase (p n loss : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 7 = ["תני", "קורט", "לבונה", "שחסר", "כל", "שהוא", "פסול"]) ∧
    (0 < p → (sufficient1890 (n-loss) p ↔ p + loss ≤ n)) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient1890
  omega

theorem consequence (p f n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 5 = ["כאן", "בלבונה", "הבאה", "עם", "המנחה"] ∧
     (words.drop 24).take 5 = ["כאן", "בלבונה", "הבאה", "בפני", "עצמה"]) ∧
    (p ≤ f → (¬ (sufficient1890 n p ↔ sufficient1890 n f) ↔ p ≤ n ∧ n < f)) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient1890
  omega

end Talmud.APinchAndAFullMeasure
