import VerifiedTalmud.Catalog
/-! 11a:13–14. The handful is taken as people ordinarily take one. The flags mark the ordinary way and an unusual way. Rav Pappa asks about taking it with the fingertips, from the sides, or from below upward; the dilemmas stand, so none is settled as valid. -/
namespace Talmud.HandfulTheWayPeopleTakeIt
open Catalog

def paragraph13 : List String := ["א\"ר", "פפא", "פשיטא", "לי", "מלא", "קומצו", "כדקמצי", "אינשי", "בעי", "רב", "פפא", "קמץ", "בראשי", "אצבעותיו", "מאי"]
def paragraph14 : List String := ["מן", "הצדדין", "מאי", "ממטה", "למעלה", "מאי", "תיקו"]

def words : List String := paragraph13 ++ paragraph14
abbrev settledValid (ordinaryWay unusualWay : Bool) : Bool := ordinaryWay && !unusualWay

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 8).take 3 = ["בעי", "רב", "פפא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 4 = ["מלא", "קומצו", "כדקמצי", "אינשי"]) ∧
    (settledValid true u = !u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 18).take 4 = ["ממטה", "למעלה", "מאי", "תיקו"]) ∧
    (settledValid o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.HandfulTheWayPeopleTakeIt
