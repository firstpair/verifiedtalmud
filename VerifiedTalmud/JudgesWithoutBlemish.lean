import VerifiedTalmud.Catalog
/-! 36b:9. The flags record freedom from wrongdoing and freedom from bodily blemish. Ameimar supplies the verse for the second requirement. A blemish disqualifies whatever the first flag. -/
namespace Talmud.JudgesWithoutBlemish
open Catalog

def words : List String := ["ואין", "הכל", "כשרין", "לדון", "דיני", "נפשות:", "מאי", "טעמא", "דתני", "רב", "יוסף", "כשם", "שב\"ד", "מנוקין", "בצדק", "כך", "מנוקין", "מכל", "מום", "אמר", "אמימר", "מאי", "קרא", "(שיר", "השירים", "ד,", "ז)", "כולך", "יפה", "רעיתי", "ומום", "אין", "בך"]

abbrev fit (righteous unblemished : Bool) := righteous && unblemished

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 2 = ["רב", "יוסף"]) else
  if p = «amemar» then decide ((words.drop 20).take 1 = ["אמימר"]) else
  false

theorem textualCase (r u : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 15).take 4 = ["כך", "מנוקין", "מכל", "מום"]) ∧
    (fit r u = true ↔ r = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases u <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 30).take 3 = ["ומום", "אין", "בך"]) ∧
    (fit r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.JudgesWithoutBlemish
