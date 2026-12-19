import VerifiedTalmud.Catalog
/-! 29a:10. The response on behalf of Rabbi Yoḥanan applies reversed presentation to both alternatives. Whole versus divided does not alter this test. For the stated reversed cases take majority strictly. Exactly half fails and one unit more meets this particular criterion. -/
namespace Talmud.MajorityUnderReversedPresentation
open Catalog

def words : List String := ["והא", "או", "קתני", "הכי", "קאמר", "יצא", "מחותך", "או", "שלם", "וזה", "וזה", "מסורס", "משיצא", "רובו", "הרי", "זה", "כילוד"]

def context29ap9 : List String := ["אמר", "לך", "רבי", "יוחנן", "אימא", "יצא", "מחותך", "ומסורס"]
def majorityTest (reversed _whole : Bool) (emerged total : Nat) :=
  reversed = true ∧ total < 2 * emerged
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context29ap9.drop 0).take 4 = ["אמר", "לך", "רבי", "יוחנן"]) else
  false

theorem textualCase (r : Bool) (n m : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["והא", "או", "קתני"] ∧
     (words.drop 5).take 7 = ["יצא", "מחותך", "או", "שלם", "וזה", "וזה", "מסורס"]) ∧
    (majorityTest r false n m ↔ majorityTest r true n m) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (w : Bool) (n : Nat) (h : 0 < n) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 5 = ["משיצא", "רובו", "הרי", "זה", "כילוד"]) ∧
    (n+1 ≤ 2*n ∧ ¬majorityTest true w n (2*n) ∧ majorityTest true w (n+1) (2*n)) := by
  refine ⟨by decide, ?_⟩
  simp [majorityTest] <;> omega

end Talmud.MajorityUnderReversedPresentation
