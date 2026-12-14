import VerifiedTalmud.Catalog
/-! 15a:4–6. The first flag marks a written debt, the second that the robber stood trial before selling. For both Rava and Rabba bar Rav Huna a robber’s debt is like an oral loan, which does not collect from liened property. With the flags as above: the robber stood trial and then sold, so his debt was publicly known. He did not stand trial for the produce, which therefore is collected only from free property. -/
namespace Talmud.RobberyDebtAndLienedProperty
open Catalog

def paragraph4 : List String := ["בין", "לרבא", "בין", "לרבה", "בר", "רב", "הונא", "מלוה", "על", "פה", "הוא", "ומלוה", "על", "פה", "אינו", "גובה", "מנכסים", "משועבדים"]
def paragraph5 : List String := ["הכא", "במאי", "עסקינן", "כשעמד", "בדין", "והדר", "זבין"]
def paragraph6 : List String := ["אי", "הכי", "פירות", "נמי", "כשעמד", "בדין", "על", "הקרן", "ולא", "עמד", "בדין", "על", "הפירות", "ומאי", "פסקא", "סתמא", "דמילתא", "כי", "תבע", "איניש", "קרנא", "תבע", "ברישא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev collectsLiened (written stoodTrial : Bool) := written || stoodTrial

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בין", "לרבא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 3).take 4 = ["לרבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 11).take 7 = ["ומלוה", "על", "פה", "אינו", "גובה", "מנכסים", "משועבדים"]) ∧
    (collectsLiened false false = false ∧ collectsLiened true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 21).take 4 = ["כשעמד", "בדין", "והדר", "זבין"]) ∧
    (collectsLiened w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RobberyDebtAndLienedProperty
