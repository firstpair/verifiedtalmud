import VerifiedTalmud.Catalog
/-! 3b:5. The flags record writing for her sake and proper signing. In the reported view a bill found in a rubbish heap can still serve. This encodes the Torah-level position under discussion. The passage adds a rabbinic requirement that is not modeled. -/
namespace Talmud.MeirFoundBill
open Catalog

def words : List String := ["ואלא", "רבי", "מאיר", "היא", "וכי", "לא", "בעי", "רבי", "מאיר", "כתיבה", "לשמה", "מדאורייתא", "מדרבנן", "בעי", "והא", "אמר", "רב", "נחמן", "אומר", "היה", "רבי", "מאיר", "אפילו", "מצאו", "באשפה"]

abbrev validMeir (_writtenForHer signedProperly : Bool) := signedProperly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["מאיר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 17).take 1 = ["נחמן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 7 = ["אומר", "היה", "רבי", "מאיר", "אפילו", "מצאו", "באשפה"]) ∧
    (validMeir false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 7 = ["וכי", "לא", "בעי", "רבי", "מאיר", "כתיבה", "לשמה"]) ∧
    (validMeir a s = validMeir b s) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases s <;> decide

end Talmud.MeirFoundBill
