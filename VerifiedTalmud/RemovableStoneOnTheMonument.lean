import VerifiedTalmud.Catalog
/-! 48a:7–9. Built for the living it is permitted; a course added for the dead makes it forbidden. Flags: built for the dead, removable. If the added course is recognizable, one removes it and the monument is permitted. Rafram bar Pappa is linked to rafram-(i), the earlier Rafram, Rav Ḥisda’s student. -/
namespace Talmud.RemovableStoneOnTheMonument
open Catalog

def paragraph7 : List String := ["ת\"ש", "נפש", "שבנאו", "לשם", "חי", "מותר", "בהנאה", "הוסיף", "בו", "דימוס", "אחד", "לשם", "מת", "אסור", "בהנאה", "הכא", "במאי", "עסקינן", "דרמא", "ביה", "מת"]
def paragraph8 : List String := ["אי", "הכי", "מאי", "איריא", "הוסיף", "כי", "לא", "הוסיף", "נמי", "לא", "צריכא", "אע\"ג", "דפנייה"]
def paragraph9 : List String := ["אמר", "רפרם", "בר", "פפא", "אמר", "רב", "חסדא", "אם", "היה", "מכירו", "חולצו", "ומותר"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev forbidden (forDead removable : Bool) := forDead && !removable

def inPassage (p : Person) : Bool :=
  if p = «rafram-(i)» then decide ((words.drop 34).take 4 = ["אמר", "רפרם", "בר", "פפא"]) else
  if p = «rav-chisda» then decide ((words.drop 38).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rafram-(i)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 7).take 8 = ["הוסיף", "בו", "דימוס", "אחד", "לשם", "מת", "אסור", "בהנאה"]) ∧
    (forbidden d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rafram-(i)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 41).take 5 = ["אם", "היה", "מכירו", "חולצו", "ומותר"]) ∧
    (forbidden d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RemovableStoneOnTheMonument
