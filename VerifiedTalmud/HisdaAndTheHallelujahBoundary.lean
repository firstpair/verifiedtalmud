import VerifiedTalmud.Catalog
/-! 117a:21. Assign one occurrence of Hallelujah to the end as Rav Ḥisda does or to the beginning as Rabbah bar Rav Huna does. The combined count is invariant. With the disputed word initially set aside, the two divisions give opposite strict majorities in word count exactly when the two sides start equal. This comparison leaves the manuscript’s ambiguity open. -/
namespace Talmud.HisdaAndTheHallelujahBoundary
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "הללויה", "סוף", "פירקא", "רבה", "בר", "רב", "הונא", "אמר", "הללויה", "ריש", "פירקא", "אמר", "רב", "חסדא", "חזינא", "להו", "לתילי", "דבי", "רב", "חנין", "בר", "רב", "דכתיב", "בהו", "הללויה", "באמצע", "פירקא", "אלמא", "מספקא", "ליה"]

def lineCounts (opening : Bool) (left right : Nat) := if opening then (left, right+1) else (left+1,right)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 6).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 3).take 3 = ["הללויה", "סוף", "פירקא"] ∧
     (words.drop 11).take 3 = ["הללויה", "ריש", "פירקא"]) ∧
    ((lineCounts true a b).1 + (lineCounts true a b).2 = (lineCounts false a b).1 + (lineCounts false a b).2) := by
  refine ⟨by decide, ?_⟩
  simp [lineCounts] <;> omega

theorem consequence (a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 25).take 8 = ["דכתיב", "בהו", "הללויה", "באמצע", "פירקא", "אלמא", "מספקא", "ליה"]) ∧
    ((a+1 > b ∧ b+1 > a) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HisdaAndTheHallelujahBoundary
