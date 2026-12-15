import VerifiedTalmud.Catalog
/-! 75a:18. The flag marks a claim to divinity. Rav Yehuda says in the name of Rav that the verse is God’s word to Hiram king of Tyre, rebuked for that claim. The first flag marks God’s foreseeing Hiram’s claim, the second that the result is in man. Foreseeing it, He created many orifices in man, showing man to be mortal. -/
namespace Talmud.HiramAndTheOrifices
open Catalog

def words : List String := ["מאי", "(יחזקאל", "כח,", "יג)", "מלאכת", "תופיך", "ונקביך", "בך", "אמר", "רב", "יהודה", "אמר", "רב", "אמר", "לו", "הקדוש", "ברוך", "הוא", "לחירם", "מלך", "צור", "בך", "נסתכלתי", "ובראתי", "נקבים", "נקבים", "באדם", "ואיכא", "דאמרי", "הכי", "קאמר", "בך", "נסתכלתי"]

abbrev rebuked (p : Person) (claimsDivinity : Bool) : Bool := decide (p = «hiram») && claimsDivinity
abbrev manyOrifices (foresawClaim inMan : Bool) : Bool := foresawClaim && inMan

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 8).take 2 = ["אמר", "רב"]) else
  if p = «hiram» then decide ((words.drop 18).take 3 = ["לחירם", "מלך", "צור"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «hiram» = true ∧
     (words.drop 13).take 8 = ["אמר", "לו", "הקדוש", "ברוך", "הוא", "לחירם", "מלך", "צור"]) ∧
    (rebuked «hiram» c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «hiram» = true ∧
     (words.drop 21).take 6 = ["בך", "נסתכלתי", "ובראתי", "נקבים", "נקבים", "באדם"]) ∧
    (manyOrifices true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HiramAndTheOrifices
