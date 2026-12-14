import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:7. Measure in handbreadths under the limit of four given by Rav Aḥlai or Rav Yeḥiel. The model takes the bound as exclusive. The same measure and bound as in the first result. -/
namespace Talmud.NarrowAlleyLimit
open Catalog

def words : List String := ["וכמה", "אמר", "רב", "אחלי", "ואיתימא", "רב", "יחיאל", "עד", "ארבעה"]

def narrow (w : Nat) := w < 4

def inPassage (p : Person) : Bool :=
  if p = «rav-yehiel» then decide ((words.drop 6).take 1 = ["יחיאל"]) else
  if p = «rav-ahlai» then decide ((words.drop 3).take 1 = ["אחלי"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rav-yehiel» = true ∧
     inPassage «rav-ahlai» = true ∧
     (words.drop 0).take 7 = ["וכמה", "אמר", "רב", "אחלי", "ואיתימא", "רב", "יחיאל"]) ∧
    (narrow w → w ≤ 3) := by
  refine ⟨by decide, ?_⟩
  unfold narrow
  omega

theorem consequence (w : Nat) :
    (inPassage «rav-yehiel» = true ∧
     inPassage «rav-ahlai» = true ∧
     (words.drop 7).take 2 = ["עד", "ארבעה"]) ∧
    (narrow w → narrow (w+1) ∨ w = 3) := by
  refine ⟨by decide, ?_⟩
  unfold narrow
  omega

end Talmud.NarrowAlleyLimit
