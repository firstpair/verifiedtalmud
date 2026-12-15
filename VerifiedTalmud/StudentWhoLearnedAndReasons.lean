import VerifiedTalmud.Catalog
/-! 2b:2. The first flag marks one who has learned, the second one who can reason. A judge who knew the court erred, or a student fit to rule, is liable; one who learned but cannot reason is not. The flags are as above. Rava says without the student’s case one would think only one who learned and reasons is liable, not one who learned and cannot reason; a student fit to rule both learned and reasons. -/
namespace Talmud.StudentWhoLearnedAndReasons
open Catalog

def words : List String := ["וידע", "אחד", "מהן", "שטעו", "או", "תלמיד", "וראוי", "להוראה:", "תרתי", "למה", "לי", "אמר", "רבא", "איצטריך", "סלקא", "דעתך", "אמינא", "הני", "מילי", "גמיר", "וסביר", "אבל", "גמיר", "ולא", "סביר", "לא"]

abbrev liableOnHisOwn (learned reasons : Bool) : Bool := learned && reasons

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["וידע", "אחד", "מהן", "שטעו", "או", "תלמיד", "וראוי", "להוראה:"]) ∧
    (liableOnHisOwn true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 9 = ["הני", "מילי", "גמיר", "וסביר", "אבל", "גמיר", "ולא", "סביר", "לא"]) ∧
    (liableOnHisOwn l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.StudentWhoLearnedAndReasons
