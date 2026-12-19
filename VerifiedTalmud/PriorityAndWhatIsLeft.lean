import VerifiedTalmud.Catalog
/-! 90b:1–3. The reply allows the first clause to borrow the wording of the second. Keep the priority schedule fixed. Recovery after collection still depends on a separate premise about whether that collection stands. When one wife dies before the husband and one after, the latter claim has priority. Take the first set of sons’ entitlement as positive and all other conditions as met. A residual payment is possible exactly when assets exceed the priority claim. -/
namespace Talmud.PriorityAndWhatIsLeft
open Catalog

def paragraph1 : List String := ["תנא", "נמי", "הראשונה", "קודמת", "לשניה:"]
def paragraph2 : List String := ["נשא", "את", "הראשונה:", "שמע", "מינה", "תלת", "שמע", "מינה", "אחת", "בחייו", "ואחת", "במותו", "יש", "להן", "כתובת", "בנין", "דכרין", "ולא", "חיישינן", "לאינצויי"]
def paragraph3 : List String := ["ממאי", "מדקתני", "שניה", "ויורשיה", "קודמים", "ליורשי", "ראשונה", "מיקדם", "הוא", "דקדמי", "הא", "איכא", "שקלי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context90ap15 : List String := ["לעולם", "אימא", "לך", "מה", "שגבה", "גבה", "איידי", "דתנא", "שניה", "ויורשיה", "קודמין", "ליורשי", "הראשונה"]
def remainderForFirst (assets second due : Nat) := min due (assets - second)
def recovered (collected keep : Bool) := collected && !keep

theorem textualCase (c : Bool) :
    ((words.drop 0).take 5 = ["תנא", "נמי", "הראשונה", "קודמת", "לשניה:"]) ∧
    (((context90ap15.drop 0).take 6 = ["לעולם", "אימא", "לך", "מה", "שגבה", "גבה"] ∧ (context90ap15.drop 6).take 7 = ["איידי", "דתנא", "שניה", "ויורשיה", "קודמין", "ליורשי", "הראשונה"]) ∧ (recovered c true ≠ recovered c false ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b d : Nat) :
    ((words.drop 13).take 4 = ["אחת", "בחייו", "ואחת", "במותו"] ∧
     (words.drop 22).take 3 = ["ולא", "חיישינן", "לאינצויי"] ∧
     (words.drop 32).take 6 = ["מיקדם", "הוא", "דקדמי", "הא", "איכא", "שקלי"]) ∧
    (0 < d → (0 < remainderForFirst a b d ↔ b < a)) := by
  refine ⟨by decide, ?_⟩
  unfold remainderForFirst
  omega

end Talmud.PriorityAndWhatIsLeft
