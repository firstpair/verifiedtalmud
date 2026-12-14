import VerifiedTalmud.Catalog
/-! 10b:12. The first flag selects the Babylonian reason, concern for the bowels; the second marks exertion on the road and the third a risk of running out of food. On this reason only exertion matters. In the West the reason is that provisions may run out. A traveler who does not exert himself but may run short is restricted only on the western reason. -/
namespace Talmud.TravelersFoodTwoReasons
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רבי", "חייא", "המהלך", "בדרך", "אל", "יאכל", "יותר", "משני", "רעבון", "מאי", "טעמא", "הכא", "תרגימו", "משום", "מעיינא", "במערבא", "אמרי", "משום", "מזוני", "מאי", "בינייהו", "איכא", "בינייהו"]

abbrev restrict (bowelsReason exerting provisionsShort : Bool) := if bowelsReason then exerting else provisionsShort

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 3 = ["אמר", "רבי", "חייא"]) else
  false

theorem textualCase (e s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 6).take 7 = ["המהלך", "בדרך", "אל", "יאכל", "יותר", "משני", "רעבון"] ∧
     (words.drop 15).take 4 = ["הכא", "תרגימו", "משום", "מעיינא"]) ∧
    (restrict true e s = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

theorem consequence (e s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 19).take 4 = ["במערבא", "אמרי", "משום", "מזוני"]) ∧
    ((restrict false e s = true ↔ s = true) ∧ restrict true false true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.TravelersFoodTwoReasons
