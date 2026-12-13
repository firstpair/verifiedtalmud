import VerifiedTalmud.Catalog
/-! 63a:13. The wording of a condition and the proposed wording of payment. -/
namespace Talmud.WritConditionalService
open Catalog

def words : List String := ["אמר", "רבא", "מתניתין", "קשיתיה", "מאי", "איריא", "דתני", "על", "מנת", "ניתני", "בשכר", "אלא", "ש\"מ", "כל", "על", "מנת", "היכא", "דיהב", "לה", "הוא"]

def terms (p : Person) (payment : Bool) := if p = «rava» then
  if payment then (words.drop 10).take 1 else (words.drop 7).take 2 else []
theorem repetition : terms «rava» false = (words.drop 14).take 2 ∧ terms «rava» true = ["בשכר"] ∧
    words.drop 16 = ["היכא","דיהב","לה","הוא"] := by decide
theorem distinguish (u : Bool) : terms «rava» u = ["על","מנת"] ↔ u = false := by cases u <;> decide

end Talmud.WritConditionalService
