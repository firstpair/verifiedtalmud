import VerifiedTalmud.Catalog
import VerifiedTalmud.VineyardAndCrimsonStrip
/-! 31b:14. In Rav Nahman bar Yitzhak’s account of the ordinance attributed to Rabban Yohanan ben Zakkai, people still peeked inside. Model an unseen outcome by none. Use a common unit for a strip of twice the half length. The rock and the horns receive equal shares. -/
namespace Talmud.WhyTheInnerDoorDidNotEndTheWatching
open Catalog

def words : List String := ["ועדיין", "היו", "מציצין", "ורואין", "הלבין", "היו", "שמחין", "לא", "הלבין", "היו", "עצבין", "התקינו", "שיהו", "קושרין", "אותו", "חציו", "בסלע", "וחציו", "בין", "קרניו", "של", "שעיר", "המשתלח"]

abbrev observed1704 (seen white : Bool) := if seen then some (Talmud.VineyardAndCrimsonStrip.joyful white) else none
def inPassage (p : Person) : Bool := [«rav-nahman-b-yitzhak»,«rabban-yochanan-b-zakkai»].contains p

theorem textualCase (s : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 0).take 4 = ["ועדיין", "היו", "מציצין", "ורואין"] ∧
     (words.drop 4).take 7 = ["הלבין", "היו", "שמחין", "לא", "הלבין", "היו", "עצבין"]) ∧
    (observed1704 s true ≠ observed1704 s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (total h : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 15).take 8 = ["חציו", "בסלע", "וחציו", "בין", "קרניו", "של", "שעיר", "המשתלח"]) ∧
    (total = 2*h → total - h = h ∧ total - h - h = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WhyTheInnerDoorDidNotEndTheWatching
