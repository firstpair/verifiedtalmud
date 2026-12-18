import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5b:28–29. Encode the specified setting and observation in the account. The model describes a reported omen and makes no claim that it predicts longevity. Read the two descriptions of the rooster conjunctively. This concerns the wording of the business omen only. -/
namespace Talmud.TwoReportedSignsInKeritot
open Catalog

def paragraph28 : List String := ["אמר", "רב", "אמי", "האי", "מאן", "דבעי", "לידע", "אי", "משכא", "שתא", "אי", "לא", "מייתי", "שרגא", "בהלין", "עשרה", "יומין", "דבין", "ריש", "שתא", "ליומא", "דכיפורי", "וניתלי", "בביתא", "דלא", "נשיב", "זיקא", "אי", "משיך", "נהוריה", "נידע", "דמסיק", "שתיה"]
def paragraph29 : List String := ["ומאן", "דבעי", "נעביד", "עיסקי", "ובעי", "דנידע", "אי", "מצלח", "עיסקי", "אי", "לא", "נירבי", "תרנגולא", "אי", "שמין", "ושפר", "נידע", "דמצלח"]

def words : List String := paragraph28 ++ paragraph29
abbrev lamp1258 (sheltered lasting : Bool) := sheltered && lasting
abbrev rooster1258 (fat handsome : Bool) := fat && handsome

def inPassage (p : Person) : Bool :=
  if p = «rav-ami-keritot» then decide ((words.drop 1).take 2 = ["רב", "אמי"]) else
  false

theorem textualCase (s l : Bool) :
    (inPassage «rav-ami-keritot» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "אמי"] ∧
     (words.drop 22).take 11 = ["וניתלי", "בביתא", "דלא", "נשיב", "זיקא", "אי", "משיך", "נהוריה", "נידע", "דמסיק", "שתיה"]) ∧
    (lamp1258 s l = true ↔ s = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (f h : Bool) :
    (inPassage «rav-ami-keritot» = true ∧
     (words.drop 46).take 5 = ["אי", "שמין", "ושפר", "נידע", "דמצלח"]) ∧
    (rooster1258 f h = false ↔ f = false ∨ h = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

end Talmud.TwoReportedSignsInKeritot
