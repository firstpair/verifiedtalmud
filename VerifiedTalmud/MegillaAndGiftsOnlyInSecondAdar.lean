import VerifiedTalmud.Catalog
/-! 6b:13–14. Item 0 is the Megilla, item 1 gifts to the poor, item 2 the special Torah portions; the flag marks that it was done in the first Adar. Only the Megilla and the gifts are repeated. The portions (item 2) are not among the two items, so by the mishna’s inference the two months are equal for them. -/
namespace Talmud.MegillaAndGiftsOnlyInSecondAdar
open Catalog

def paragraph13 : List String := ["מתני׳", "קראו", "את", "המגילה", "באדר", "הראשון", "ונתעברה", "השנה", "קורין", "אותה", "באדר", "שני", "אין", "בין", "אדר", "הראשון", "לאדר", "השני", "אלא", "קריאת", "המגילה", "ומתנות", "לאביונים:"]
def paragraph14 : List String := ["גמ׳", "הא", "לענין", "סדר", "פרשיות", "זה", "וזה", "שוין"]

def words : List String := paragraph13 ++ paragraph14
abbrev mustRepeat (item : Nat) (doneInFirst : Bool) : Bool := doneInFirst && decide (item < 2)

theorem textualCase (d : Bool) :
    ((words.drop 12).take 10 = ["אין", "בין", "אדר", "הראשון", "לאדר", "השני", "אלא", "קריאת", "המגילה", "ומתנות"]) ∧
    (mustRepeat 0 d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 24).take 7 = ["הא", "לענין", "סדר", "פרשיות", "זה", "וזה", "שוין"]) ∧
    (mustRepeat 2 d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MegillaAndGiftsOnlyInSecondAdar
