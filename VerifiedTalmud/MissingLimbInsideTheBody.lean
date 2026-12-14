import VerifiedTalmud.Catalog
/-! 39a:15–17. Whether a limb missing inside the body counts as a missing limb. Flags: something is missing inside; “unblemished” is read to cover every blemish. If “unblemished” forbids only external blemishes, the internal lack does not disqualify; if it includes every blemish, it does. -/
namespace Talmud.MissingLimbInsideTheBody
open Catalog

def paragraph15 : List String := ["בעי", "רב", "אחדבוי", "בר", "אמי", "יש", "מחוסר", "אבר", "מבפנים", "או", "אין", "מחוסר", "אבר", "מבפנים", "למאי", "אי", "לבכור", "(דברים", "טו,", "כא)", "פסח", "או", "עור", "כתיב"]
def paragraph16 : List String := ["אי", "לקדשים", "(ויקרא", "כב", "כב)", "עורת", "או", "שבור", "כתיב", "לאישחוטי", "ולאיפרוקי", "לא", "איבעיא", "לן", "כי", "מיבעיא", "לן", "לאיפסולי", "מאי"]
def paragraph17 : List String := ["(ויקרא", "כב,", "כא)", "תמים", "יהיה", "לרצון", "אמר", "רחמנא", "תמים", "אין", "חסרון", "לא", "או", "דלמא", "תמים", "יהיה", "לרבות", "כל", "מום", "לא", "יהיה", "בו", "מה", "מום", "מאבראי", "אף", "חסרון", "מאבראי"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev disqualifies (missingInside readsAllBlemishes : Bool) := missingInside && readsAllBlemishes

def inPassage (p : Person) : Bool :=
  if p = «rav-achadvoi-b-ami» then decide ((words.drop 0).take 5 = ["בעי", "רב", "אחדבוי", "בר", "אמי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     (words.drop 0).take 9 = ["בעי", "רב", "אחדבוי", "בר", "אמי", "יש", "מחוסר", "אבר", "מבפנים"]) ∧
    (disqualifies false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     (words.drop 46).take 9 = ["תמים", "יהיה", "לרצון", "אמר", "רחמנא", "תמים", "אין", "חסרון", "לא"]) ∧
    (disqualifies true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MissingLimbInsideTheBody
