import VerifiedTalmud.Catalog
/-! 15b:12–13. No share. The flag says whether he spits. -/
namespace Talmud.SpittingWhileWhispering
open Catalog

def paragraph12 : List String := ["ואלא", "כי", "אמר", "אסור", "דאיכא", "מכה", "אי", "דאיכא", "מכה", "אסור", "ותו", "לא", "והתנן", "הלוחש", "על", "המכה", "אין", "לו", "חלק", "לעולם", "הבא", "הא", "איתמר", "עלה", "א\"ר", "יוחנן", "ברוקק", "שנו", "לפי", "שאין", "מזכירין", "שם", "שמים", "על", "הרקיקה:"]
def paragraph13 : List String := ["ב\"ד", "מהלכין", "ושתי", "תודות", "אחריהן", "וכו':", "למימרא", "דבית", "דין", "קמי", "תודה", "אזלי", "והכתיב", "(נחמיה", "יב,", "לב)", "וילך", "אחריהם", "הושעיה", "וחצי", "שרי", "יהודה", "הכי", "קאמר", "בית", "דין", "מהלכין", "ושתי", "תודות", "מהלכות", "ובית", "דין", "אחריהם"]

def words : List String := paragraph12 ++ paragraph13
abbrev noShare4003 (spits : Bool) : Bool := spits

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 8 = ["הלוחש", "על", "המכה", "אין", "לו", "חלק", "לעולם", "הבא"]) ∧
    (noShare4003 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 4 = ["א\"ר", "יוחנן", "ברוקק", "שנו"]) ∧
    (noShare4003 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpittingWhileWhispering
