import VerifiedTalmud.Catalog
/-! 113b:15–16. Assume equal shares and one collecting valley plus n others. Count wood in a common unit before compensation. Use a common valuation and full reimbursement by the other owners. The text does not supply an allocation ratio. -/
namespace Talmud.OneValleyAndTheSharedBurden
open Catalog

def paragraph15 : List String := ["והא", "לא", "קא", "עבדי", "כדאמר", "מלכא", "מלכא", "אמר", "זילו", "וקטלו", "מכל", "באגי", "ואינהו", "אזלו", "וקטלו", "מחד", "באגא"]
def paragraph16 : List String := ["שלוחא", "דמלכא", "כמלכא", "ולא", "טרח", "ואינהו", "אפסיד", "אנפשייהו", "דאיבעי", "להו", "דאינקוט", "מכוליה", "באגי", "ומשקל", "דמי"]

def words : List String := paragraph15 ++ paragraph16
abbrev collected (others share : Nat) := (others+1)*share
abbrev reimbursement (others share : Nat) := others*share

theorem textualCase (n s : Nat) :
    ((words.drop 10).take 2 = ["מכל", "באגי"] ∧
     (words.drop 15).take 2 = ["מחד", "באגא"]) ∧
    (collected n s = reimbursement n s + s) := by
  refine ⟨by decide, ?_⟩
  simp [collected,reimbursement,Nat.add_mul]

theorem consequence (n s : Nat) :
    ((words.drop 17).take 3 = ["שלוחא", "דמלכא", "כמלכא"] ∧
     (words.drop 27).take 5 = ["דאינקוט", "מכוליה", "באגי", "ומשקל", "דמי"]) ∧
    (collected n s - reimbursement n s = s) := by
  refine ⟨by decide, ?_⟩
  simp [collected,reimbursement,Nat.add_mul]

end Talmud.OneValleyAndTheSharedBurden
