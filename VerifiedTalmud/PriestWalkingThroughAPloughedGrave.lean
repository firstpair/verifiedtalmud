import VerifiedTalmud.Catalog
/-! 29a:12–13. The first flag says the person is a priest, the second that the impurity there is only rabbinic. A priest may not walk into impurity of Torah law. A person may blow away the earth of a beit haperas and walk on, since that impurity is rabbinic; so even a priest may go there. -/
namespace Talmud.PriestWalkingThroughAPloughedGrave
open Catalog

def paragraph12 : List String := ["אם", "היה", "כהן", "מטמאהו", "מתרומתו", "כו':", "איהו", "גופיה", "היכי", "אזיל"]
def paragraph13 : List String := ["לבית", "הפרס", "דרבנן", "דאמר", "רב", "יהודה", "אמר", "רב", "מנפח", "אדם", "בית", "הפרס", "והולך"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayGo (priest rabbinicOnly : Bool) : Bool := !priest || rabbinicOnly

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 16).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 4 = ["איהו", "גופיה", "היכי", "אזיל"]) ∧
    (mayGo true false = false ∧ mayGo false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 5 = ["מנפח", "אדם", "בית", "הפרס", "והולך"]) ∧
    (mayGo p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PriestWalkingThroughAPloughedGrave
