import VerifiedTalmud.Catalog
/-! 16a:3. Treat the speech as a report about Abraham. A promise and present availability are distinct propositions. Fix the promise and the unsuccessful search for a place for Sarah as reported by the speaker. -/
namespace Talmud.AbrahamsResponseAtSarahsBurial
open Catalog

def words : List String := ["ויהי", "היום", "ויבואו", "בני", "האלהים", "להתיצב", "וגו'", "ויאמר", "ה'", "אל", "השטן", "אי", "מזה", "תבא", "ויען", "השטן", "את", "ה'", "ויאמר", "משוט", "בארץ", "[וגו']", "אמר", "לפניו", "רבש\"ע", "שטתי", "בכל", "העולם", "ולא", "מצאתי", "כעבדך", "אברהם", "שאמרת", "לו", "(בראשית", "יג,", "יז)", "קום", "התהלך", "בארץ", "לארכה", "ולרחבה", "כי", "לך", "אתננה", "ובשעה", "שבקש", "לקבור", "שרה", "לא", "מצא", "מקום", "לקוברה", "ולא", "הרהר", "אחר", "מדותיך"]

abbrev account (promised placeFound objected : Bool) := promised && !placeFound && !objected

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 31).take 1 = ["אברהם"]) else
  if p = «sarah» then decide ((words.drop 48).take 1 = ["שרה"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 28).take 4 = ["ולא", "מצאתי", "כעבדך", "אברהם"] ∧
     (words.drop 42).take 3 = ["כי", "לך", "אתננה"]) ∧
    (∃ p : Bool, account true p false = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 45).take 12 = ["ובשעה", "שבקש", "לקבור", "שרה", "לא", "מצא", "מקום", "לקוברה", "ולא", "הרהר", "אחר", "מדותיך"]) ∧
    (account true false o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AbrahamsResponseAtSarahsBurial
