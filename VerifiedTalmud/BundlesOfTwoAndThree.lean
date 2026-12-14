import VerifiedTalmud.Catalog
/-! 155a:7. Rav Yehuda explains that the first kind is tied in two places and the second in three. One may turn something into fodder, but may not toil over what is already fodder. -/
namespace Talmud.BundlesOfTwoAndThree
open Catalog

def words : List String := ["רב", "יהודה", "אמר", "הן", "הן", "פקיעין", "הן", "הן", "זירין", "פקיעין", "תרי", "זירין", "תלתא", "כיפין", "דארזי", "וה\"ק", "מתירין", "פקיעי", "עמיר", "לפני", "בהמה", "אבל", "פספוסי", "לא", "וכיפין", "פספוסי", "נמי", "מפספסינן", "אבל", "לא", "הזירין", "לפספס", "אלא", "להתיר", "אמר", "רבא", "מאי", "טעמא", "דרבי", "יהודה", "קסבר", "שווי", "אוכלא", "משוינן", "מטרח", "באוכלא", "לא", "טרחינן"]

abbrev allowed (makesFodder alreadyFodder : Bool) := makesFodder && !alreadyFodder

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["רב", "יהודה", "אמר", "הן"]) else
  if p = «rava» then decide ((words.drop 34).take 3 = ["אמר", "רבא", "מאי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 38).take 3 = ["דרבי", "יהודה", "קסבר"]) else
  false

theorem textualCase (p z : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 4 = ["פקיעין", "תרי", "זירין", "תלתא"]) ∧
    (p = 2 → z = 3 → p < z) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 7 = ["שווי", "אוכלא", "משוינן", "מטרח", "באוכלא", "לא", "טרחינן"]) ∧
    (allowed true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BundlesOfTwoAndThree
