import VerifiedTalmud.Catalog
/-! 8b:4. Measure lengths in one unit with truncated subtraction. This is Rav Yehuda’s explanation of preparing a niche. Assume positive additions to the length and to the width. -/
namespace Talmud.PreparingBurialNiches
open Catalog

def words : List String := ["אבל", "מחנכין", "את", "הכוכין:", "כיצד", "מחנכין", "אמר", "רב", "יהודה", "שאם", "היה", "ארוך", "מקצרו", "במתניתא", "תנא", "מאריך", "בו", "ומרחיב", "בו:"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 1 = ["יהודה"]) else
  false

theorem textualCase (cut old : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 9).take 4 = ["שאם", "היה", "ארוך", "מקצרו"]) ∧
    (cut ≤ old → old - cut ≤ old) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b l w : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 15).take 4 = ["מאריך", "בו", "ומרחיב", "בו:"]) ∧
    (0 < a → 0 < b → l < l + a ∧ w < w + b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PreparingBurialNiches
