import VerifiedTalmud.Catalog
/-! 85a:16–17. The first flag says the father repented, the second that he is still enduring among the people. The baraita speaks of one who repented, who again counts as one of “your people”. Rav Pineḥas, cited here, is not in the catalog. Only one enduring among the people is protected, not one whose execution is imminent. Rav Mari is taken to be the catalog’s Rav Mari son of Rachel. -/
namespace Talmud.StrikingAFatherWhoRepented
open Catalog

def paragraph16 : List String := ["אי", "הכי", "בנו", "נמי", "כדאמר", "רב", "פינחס", "בשעשה", "תשובה", "הכא", "נמי", "בשעשה", "תשובה"]
def paragraph17 : List String := ["אי", "הכי", "אחר", "נמי", "אמר", "רב", "מרי", "בעמך", "במקוים", "שבעמך"]

def words : List String := paragraph16 ++ paragraph17
abbrev protectedFather (repented enduring : Bool) : Bool := repented && enduring

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 18).take 2 = ["רב", "מרי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 4).take 5 = ["כדאמר", "רב", "פינחס", "בשעשה", "תשובה"]) ∧
    (protectedFather false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 20).take 3 = ["בעמך", "במקוים", "שבעמך"]) ∧
    (protectedFather r false = false ∧ protectedFather true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.StrikingAFatherWhoRepented
