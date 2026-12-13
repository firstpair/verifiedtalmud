import VerifiedTalmud.Catalog
import VerifiedTalmud.LakishAndTheDirectionOfTheMarriageClaim
/-! 89b:12–13. The entire twenty-one-word case after Hiyya’s introduction equals the final twenty-one words of the parallel. The last introductory words differ. Model collection as available by writing or by an independent ground. Given collection, the independent ground is forced precisely when writing is excluded. -/
namespace Talmud.HiyyaAndTheBetrothalParallel
open Catalog

def paragraph12 : List String := ["ואלא", "מדתני", "רב", "חייא", "בר", "אבין", "אשתו", "ארוסה", "לא", "אונן", "ולא", "מיטמא", "לה", "וכן", "היא", "לא", "אוננת", "ולא", "מיטמאה", "לו", "מתה", "אינו", "יורשה", "מת", "הוא", "גובה", "כתובתה"]
def paragraph13 : List String := ["דלמא", "דכתב", "לה", "וכ\"ת", "אי", "כתב", "לה", "מאי", "למימרא", "מתה", "אינו", "יורשה", "איצטריכא", "ליה"]

def words : List String := paragraph12 ++ paragraph13
def other := LakishAndTheDirectionOfTheMarriageClaim.paragraph13
def grant (written independent : Bool) := written || independent

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 2).take 4 = ["רב", "חייא", "בר", "אבין"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 6).take 4 = ["אשתו", "ארוסה", "לא", "אונן"] ∧
     (words.drop 13).take 4 = ["וכן", "היא", "לא", "אוננת"] ∧
     (words.drop 20).take 7 = ["מתה", "אינו", "יורשה", "מת", "הוא", "גובה", "כתובתה"]) ∧
    (paragraph12.drop 6 = other.drop 31 ∧ (paragraph12.drop 6).length = 21 ∧ paragraph12[5]? ≠ other[30]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 23).take 4 = ["מת", "הוא", "גובה", "כתובתה"] ∧
     (words.drop 27).take 3 = ["דלמא", "דכתב", "לה"] ∧
     (words.drop 36).take 5 = ["מתה", "אינו", "יורשה", "איצטריכא", "ליה"]) ∧
    ((∀ g : Bool, grant w g = true → g = true) ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HiyyaAndTheBetrothalParallel
