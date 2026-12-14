import VerifiedTalmud.Catalog
/-! 93a:19–20. Rav Naḥman bar Yitzḥak: there are four bailees, but the renter and the paid bailee share one law. The first flag marks negligence, the second that he could have prevented the loss. What could he have done? -/
namespace Talmud.FourBaileesThreeLaws
open Catalog

def paragraph19 : List String := ["אי", "הכי", "ארבעה", "שלשה", "נינהו", "אמר", "רב", "נחמן", "בר", "יצחק", "ד'", "שומרין", "ודיניהם", "שלשה"]
def paragraph20 : List String := ["ההוא", "רעיא", "דהוה", "קא", "רעי", "חיותא", "אגודא", "דנהר", "פפא", "שריג", "חדא", "מינייהו", "ונפלת", "למיא", "אתא", "לקמיה", "דרבה", "ופטריה", "אמר", "מאי", "הו\"ל", "למעבד"]

def words : List String := paragraph19 ++ paragraph20
abbrev laws (kinds merged : Nat) : Nat := kinds - merged
abbrev liable (negligent couldPrevent : Bool) : Bool := negligent && couldPrevent

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 5).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 30).take 2 = ["דרבה", "ופטריה"]) else
  false

theorem textualCase (k m : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 10).take 4 = ["ד'", "שומרין", "ודיניהם", "שלשה"]) ∧
    (k = 4 → m = 1 → laws k m = 3) := by
  refine ⟨by decide, ?_⟩
  unfold laws
  omega

theorem consequence (n : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 28).take 4 = ["אתא", "לקמיה", "דרבה", "ופטריה"]) ∧
    (liable n false = false ∧ liable true true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FourBaileesThreeLaws
