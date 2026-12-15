import VerifiedTalmud.Catalog
/-! 9a:13. Measure disjoint lengths for the headpiece, loose interval and held end. Rav Ashi assigns the animal separately to the rider. Assume no overlap or other pieces. -/
namespace Talmud.RiderHolderAndUnclaimedReins
open Catalog

def words : List String := ["אמר", "רב", "אשי", "זה", "קנה", "חמור", "ובית", "פגיה", "וזה", "קנה", "מה", "שתפוס", "בידו", "והשאר", "לא", "קנה", "לא", "זה", "ולא", "זה"]

abbrev claimedLength (attached held : Nat) := attached + held

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a loose h : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 13 = ["אמר", "רב", "אשי", "זה", "קנה", "חמור", "ובית", "פגיה", "וזה", "קנה", "מה", "שתפוס", "בידו"] ∧
     (words.drop 13).take 7 = ["והשאר", "לא", "קנה", "לא", "זה", "ולא", "זה"]) ∧
    (a + loose + h - claimedLength a h = loose) := by
  refine ⟨by decide, ?_⟩
  unfold claimedLength; omega

theorem consequence (a h loose : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 12 = ["וזה", "קנה", "מה", "שתפוס", "בידו", "והשאר", "לא", "קנה", "לא", "זה", "ולא", "זה"]) ∧
    (claimedLength a h = a + loose + h ↔ loose = 0) := by
  refine ⟨by decide, ?_⟩
  unfold claimedLength; omega

end Talmud.RiderHolderAndUnclaimedReins
