import VerifiedTalmud.Catalog
/-! 96b:9. A comparison based on the enactment of Usha. -/
namespace Talmud.UsufructStatus
open Catalog

def words : List String := ["אמר", "רבא", "בעל", "לא", "שואל", "הוי", "ולא", "שוכר", "הוי", "אלא", "לוקח", "הוי", "מדרבי", "יוסי", "בר'", "חנינא", "דאמר", "רבי", "יוסי", "ברבי", "חנינא", "באושא", "התקינו", "האשה", "שמכרה", "בנכסי", "מלוג", "בחיי", "בעלה", "ומתה", "הבעל", "מוציא", "מיד", "הלקוחות"]

def status (a b : Person) := if (a,b) = («rava»,«rabbi-yose-b-chanina») then words[10]? else none
theorem contrast : status «rava» «rabbi-yose-b-chanina» = some "לוקח" ∧ [words[4]!,words[7]!] = ["שואל","שוכר"] ∧
    (words.drop 21).take 2 = ["באושא","התקינו"] := by decide
theorem uniqueTerm : ([4,7,10].filter (fun i => words[i]? == status «rava» «rabbi-yose-b-chanina»)) = [10] ∧
    words.drop 30 = ["הבעל","מוציא","מיד","הלקוחות"] := by decide

end Talmud.UsufructStatus
