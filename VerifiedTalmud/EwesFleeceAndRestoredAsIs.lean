import VerifiedTalmud.Catalog
/-! 43b:6–7. The flag marks the view that he pays for the increase, the number the fleece or offspring added. On that view he pays for the ewe and its fleece and offspring; on the other view the robbed item is returned as it is. The first flag marks a decrease, the second an increase. Beit Shammai penalize the robber both for the decrease and for the increase. The Tannaim are written with abbreviations and are not named. -/
namespace Talmud.EwesFleeceAndRestoredAsIs
open Catalog

def paragraph6 : List String := ["ובפלוגתא", "דהני", "תנאי", "דתניא", "הגוזל", "את", "הרחל", "גזזה", "וילדה", "משלם", "אותה", "ואת", "גיזותיה", "ואת", "ולדותיה", "דברי", "ר\"מ", "ר'", "יהודה", "אומר", "גזילה", "חוזרת", "בעיניה"]
def paragraph7 : List String := ["דיקא", "נמי", "דקתני", "ב\"ש", "אומרים", "ילקה", "בחסר", "וביתר", "וב\"ה", "אומרים", "כשעת", "הוצאה", "ש\"מ:"]

def words : List String := paragraph6 ++ paragraph7
abbrev payment (meirView : Bool) (extras : Nat) : Nat := if meirView then 1 + extras else 1
abbrev shammaiPenalty (decrease increase : Bool) : Bool := decrease || increase

theorem textualCase  :
    ((words.drop 9).take 6 = ["משלם", "אותה", "ואת", "גיזותיה", "ואת", "ולדותיה"]) ∧
    (payment true 2 = 3 ∧ payment false 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d i : Bool) :
    ((words.drop 28).take 3 = ["ילקה", "בחסר", "וביתר"]) ∧
    (shammaiPenalty d true = true ∧ shammaiPenalty true i = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

end Talmud.EwesFleeceAndRestoredAsIs
