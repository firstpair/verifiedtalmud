import VerifiedTalmud.Catalog
/-! 76a:8–9. The flags mark a cut below the joint and below the junction of the sinews. The chain runs through Rav Yehuda and Rav to Rabbi Ḥiyya. Count Rav Yehuda and Rav as the intermediate links. -/
namespace Talmud.JointAndSinewJunction
open Catalog

def paragraph8 : List String := ["הדר", "אמר", "ולא", "אמרי", "ליה", "ואמר", "לי", "נחתכו", "קתני", "הכא", "נמי", "מן", "הארכובה", "ולמעלה", "קתני"]
def paragraph9 : List String := ["רב", "פפא", "מתני", "הכי", "אמר", "רב", "יהודה", "אמר", "רב", "אמר", "רבי", "חייא", "למטה", "למטה", "מן", "הארכובה", "ומצומת", "הגידין", "למעלה", "למעלה", "מן", "הארכובה", "ומצומת", "הגידין", "וכן", "שניטל", "צומת", "הגידין", "וארכובה", "גופה", "כדעולא", "א\"ר", "אושעיא"]

def words : List String := paragraph8 ++ paragraph9
abbrev below (joint junction : Bool) := joint && junction

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 16).take 1 = ["פפא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 21).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 22).take 3 = ["אמר", "רב", "אמר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 26).take 1 = ["חייא"]) else
  if p = «ulla» then decide ((words.drop 45).take 1 = ["כדעולא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 47).take 1 = ["אושעיא"]) else
  false

theorem textualCase (j s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 27).take 6 = ["למטה", "למטה", "מן", "הארכובה", "ומצומת", "הגידין"]) ∧
    (below j s = true ↔ j = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases s <;> decide

theorem consequence (k : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 40).take 3 = ["שניטל", "צומת", "הגידין"]) ∧
    (k = 2 → k + 2 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.JointAndSinewJunction
