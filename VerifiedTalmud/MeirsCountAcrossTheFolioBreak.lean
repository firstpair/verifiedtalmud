import VerifiedTalmud.Catalog
/-! 31b:10. Read the fragment with the baraita just above and the continuation at Yoma 32a. Four further immersions contribute two each, the first contributes two and no final extra act is needed. Use the continuation’s comparison with the Rabbis. Solve for the final sanctification on removal of the sacred garments. -/
namespace Talmud.MeirsCountAcrossTheFolioBreak
open Catalog

def words : List String := ["בשלמא", "לרבי", "מאיר", "היינו", "דמשכחת", "לה"]

abbrev total (middle first last : Nat) := 2 * middle + first + last

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["לרבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 3 = ["בשלמא", "לרבי", "מאיר"]) ∧
    (total 4 2 0 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 3 = ["היינו", "דמשכחת", "לה"]) ∧
    (total 4 1 n = total 4 2 0 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

end Talmud.MeirsCountAcrossTheFolioBreak
