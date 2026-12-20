import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 86a:15. Use Yaakov of Karḥina’s teaching in the exchange about Rav Yehuda. Take integer handbreadths above a common floor. Only the lower ends of the reeds must be below the surface in this test. Keep the ends fixed. Express both water levels relative to the same floor and work in whole handbreadths. -/
namespace Talmud.TheEndsOfTheReeds
open Catalog

def words : List String := ["ותו", "הא", "דאמר", "רב", "יהודה", "למעלה", "למעלה", "מן", "המים", "מאי", "שנא", "למעלה", "ממש", "דלא", "דעריבי", "מיא", "למעלה", "מן", "המים", "נמי", "הא", "עריבי", "מיא", "אמר", "ליה", "לא", "שמיע", "לך", "הא", "דתני", "יעקב", "קרחינאה", "צריך", "שישקע", "ראשי", "קנים", "במים", "טפח"]


def immersed (surface endHeight : Nat) := 1 ≤ surface - endHeight

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  if p = «yaakov-from-karhina» then decide ((words.drop 30).take 2 = ["יעקב", "קרחינאה"]) else
  false

theorem theWaterline (top s e : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «yaakov-from-karhina» = true ∧
     (words.drop 5).take 4 = ["למעלה", "למעלה", "מן", "המים"] ∧
     (words.drop 30).take 8 = ["יעקב", "קרחינאה", "צריך", "שישקע", "ראשי", "קנים", "במים", "טפח"]) ∧
    (top > s → (immersed s e ↔ e < s ∧ e < top)) := by
  refine ⟨by decide, ?_⟩
  unfold immersed
  omega

theorem fallByOne (s e : Nat) :
    (inPassage «yaakov-from-karhina» = true ∧
     (words.drop 32).take 6 = ["צריך", "שישקע", "ראשי", "קנים", "במים", "טפח"]) ∧
    ((immersed (s+1) e ∧ ¬immersed s e) ↔ e = s) := by
  refine ⟨by decide, ?_⟩
  unfold immersed
  omega

end Talmud.TheEndsOfTheReeds
