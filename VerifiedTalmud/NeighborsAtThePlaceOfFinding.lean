import VerifiedTalmud.Catalog
import VerifiedTalmud.Proclamation
/-! 28a:13–14. Use the neighbors at the place of finding as the local input in the earlier proclamation model. Knowledge among neighbors of the owner is a different fact. The heading resumes Rabbi Yehuda’s timetable in 28a:12. At three festivals and seven more days his test is met even with no local notice. -/
namespace Talmud.NeighborsAtThePlaceOfFinding
open Catalog

def paragraph13 : List String := ["גמ׳", "תנא", "שכני", "אבידה", "מאי", "שכני", "אבידה", "אילימא", "שכינים", "דבעל", "אבידה", "אי", "ידע", "ליה", "ליזול", "ולהדריה", "נהליה", "אלא", "שכני", "מקום", "שנמצאת", "בו", "אבידה:"]
def paragraph14 : List String := ["רבי", "יהודה", "אומר", "כו':"]

def words : List String := paragraph13 ++ paragraph14
abbrev record1382 (place _owner : Bool) : Talmud.Proclamation.Record := ⟨3, 7, place⟩

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (p o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 6 = ["אלא", "שכני", "מקום", "שנמצאת", "בו", "אבידה:"]) ∧
    ((record1382 p o).neighborsKnow = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 4 = ["רבי", "יהודה", "אומר", "כו':"]) ∧
    (Talmud.Proclamation.fulfilled «rabbi-yehudah-b-ilai» (record1382 false o) ∧ (record1382 false o).neighborsKnow = false) := by
  refine ⟨by decide, ?_⟩
  unfold Talmud.Proclamation.fulfilled; cases o <;> decide

end Talmud.NeighborsAtThePlaceOfFinding
