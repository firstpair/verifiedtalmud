import VerifiedTalmud.Catalog
/-! 39b:2–4. The flags say the relatives are paternal brothers, that the property is land, and that no stack marks the harvest. At first only paternal brothers over land without a publicized harvest were refused; the Gemara then concludes no relative is appointed. The first flag says the recipient may be a relative of a minor, the second that a minor may be put into a captive’s property. The sister may be a relative of the minor heir if the grandmother has died; the grandchild may be a minor entering a captive’s estate if she is alive. Neither may be given. -/
namespace Talmud.RelativesAndTheCaptivesProperty
open Catalog

def paragraph2 : List String := ["ולא", "אמרן", "אלא", "באחי", "דאבא", "אבל", "באחי", "דאמא", "לית", "לן", "בה", "ואחי", "דאבא", "נמי", "לא", "אמרן", "אלא", "בארעתא", "אבל", "בבתי", "לית", "לן", "בה", "ובארעתא", "נמי", "לא", "אמרן", "אלא", "דלא", "עביד", "עיטדא", "אבל", "עביד", "עיטדא", "קלא", "אית", "לה"]
def paragraph3 : List String := ["ולא", "היא", "לא", "שנא", "אחי", "דאבא", "ולא", "שנא", "אחי", "דאמא", "לא", "שנא", "ארעתא", "ולא", "שנא", "בתי", "ולא", "שנא", "עביד", "עיטדא", "לא", "שנא", "לא", "עביד", "עיטדא", "לא", "מחתינן"]
def paragraph4 : List String := ["ההיא", "סבתא", "דהויא", "לה", "תלת", "בנתא", "אישתבאי", "איהי", "וחדא", "ברתא", "אידך", "תרתי", "בנתא", "שכיבא", "חדא", "מינייהו", "ושבקה", "ינוקא", "אמר", "אביי", "היכי", "נעביד", "לוקמינהו", "לנכסי", "בידא", "דאחתא", "דלמא", "שכיבא", "סבתא", "ואין", "מורידין", "קרוב", "לנכסי", "קטן", "נוקמינהו", "לנכסיה", "בידא", "דינוקא", "דלמא", "לא", "שכיבא", "סבתא", "ואין", "מורידין", "קטן", "לנכסי", "שבוי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev appointedInitially (paternal land noMarker : Bool) : Bool := !(paternal && land && noMarker)
abbrev mayGive (toRelative toMinor : Bool) : Bool := !toRelative && !toMinor

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 83).take 1 = ["אביי"]) else
  false

theorem textualCase (p l n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 11 = ["ולא", "אמרן", "אלא", "באחי", "דאבא", "אבל", "באחי", "דאמא", "לית", "לן", "בה"]) ∧
    (appointedInitially p l n = false ↔ p = true ∧ l = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> cases n <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 82).take 8 = ["אמר", "אביי", "היכי", "נעביד", "לוקמינהו", "לנכסי", "בידא", "דאחתא"]) ∧
    (mayGive true false = false ∧ mayGive false true = false ∧ mayGive false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RelativesAndTheCaptivesProperty
