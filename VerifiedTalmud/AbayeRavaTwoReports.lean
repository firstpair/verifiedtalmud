import VerifiedTalmud.Catalog
/-! 25b:8. One version places the Abaye and Rava dispute at contact, the other at mere visibility. The two reports differ for a given speaker exactly when the Abaye indicator differs from the contact indicator. The final distinction agrees across both situations with Abaye in the first report and Rava in the second. -/
namespace Talmud.AbayeRavaTwoReports
open Catalog

def words : List String := ["אתמר", "עקבו", "רואה", "את", "הערוה", "מותר", "נוגע", "אביי", "אמר", "אסור", "ורבא", "אמר", "מותר", "רב", "זביד", "מתני", "לה", "להא", "שמעתא", "הכי", "רב", "חיננא", "בריה", "דרב", "איקא", "מתני", "לה", "הכי", "נוגע", "דברי", "הכל", "אסור", "רואה", "אביי", "אמר", "אסור", "רבא", "אמר", "מותר", "לא", "נתנה", "תורה", "למלאכי", "השרת", "והלכתא", "נוגע", "אסור", "רואה", "מותר"]

def firstReport (abaye contact : Bool) := !(abaye && contact)
def secondReport (abaye contact : Bool) := !abaye && !contact
def finalRule (contact : Bool) := !contact

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 36).take 1 = ["רבא"]) else
  false

theorem textualCase (a c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 7 = ["נוגע", "אביי", "אמר", "אסור", "ורבא", "אמר", "מותר"] ∧
     (words.drop 28).take 11 = ["נוגע", "דברי", "הכל", "אסור", "רואה", "אביי", "אמר", "אסור", "רבא", "אמר", "מותר"]) ∧
    (firstReport a c ≠ secondReport a c ↔ a ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 44).take 5 = ["והלכתא", "נוגע", "אסור", "רואה", "מותר"]) ∧
    (firstReport true c = finalRule c ∧ secondReport false c = finalRule c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AbayeRavaTwoReports
