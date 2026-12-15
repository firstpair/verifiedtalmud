import VerifiedTalmud.Catalog
/-! 45a:13–15. Test a positive proper subgroup against the three-person threshold. Leave voluntary participation by two open. Use threshold crossing to distinguish the two cited permission cases. -/
namespace Talmud.ThirdDinerAndTheWaitersPermission
open Catalog

def paragraph13 : List String := ["תא", "שמע", "שלשה", "שאכלו", "כאחת", "חייבין", "לזמן", "ואין", "רשאין", "ליחלק", "שלשה", "אין", "שנים", "לא"]
def paragraph14 : List String := ["שאני", "התם", "דקבעו", "להו", "בחובה", "מעיקרא"]
def paragraph15 : List String := ["תא", "שמע", "השמש", "שהיה", "משמש", "על", "השנים", "הרי", "זה", "אוכל", "עמהם", "אע\"פ", "שלא", "נתנו", "לו", "רשות", "היה", "משמש", "על", "השלשה", "הרי", "זה", "אינו", "אוכל", "עמהם", "אלא", "אם", "כן", "נתנו", "לו", "רשות"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev boundGroup (n : Nat) := 3 ≤ n
abbrev completesGroup (n : Nat) := ¬ boundGroup n ∧ boundGroup (n+1)

theorem textualCase (n : Nat) :
    ((words.drop 2).take 8 = ["שלשה", "שאכלו", "כאחת", "חייבין", "לזמן", "ואין", "רשאין", "ליחלק"] ∧
     (words.drop 16).take 4 = ["דקבעו", "להו", "בחובה", "מעיקרא"]) ∧
    (0 < n → n < 3 → boundGroup 3 ∧ ¬ boundGroup n ∧ ¬ boundGroup (3-n)) := by
  refine ⟨by decide, ?_⟩
  unfold boundGroup
  omega

theorem consequence (n : Nat) :
    ((words.drop 22).take 5 = ["השמש", "שהיה", "משמש", "על", "השנים"] ∧
     (words.drop 36).take 15 = ["היה", "משמש", "על", "השלשה", "הרי", "זה", "אינו", "אוכל", "עמהם", "אלא", "אם", "כן", "נתנו", "לו", "רשות"]) ∧
    (completesGroup n ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold completesGroup boundGroup
  omega

end Talmud.ThirdDinerAndTheWaitersPermission
