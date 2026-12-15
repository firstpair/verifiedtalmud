import VerifiedTalmud.Catalog
/-! 2b:13–14. Use one dimension in cubits and assume the other requirements of division. The public gate case is distinct. Assume a marker takes no width and compare a wall consuming one unit. -/
namespace Talmud.CourtyardDivisionAndPrivacyEvidence
open Catalog

def paragraph13 : List String := ["ת\"ש", "כופין", "אותו", "לבנות", "בית", "שער", "ודלת", "לחצר", "ש\"מ", "היזק", "ראיה", "שמיה", "היזק", "הזיקא", "דרבים", "שאני"]
def paragraph14 : List String := ["ודיחיד", "לא", "תא", "שמע", "אין", "חולקין", "את", "החצר", "עד", "שיהא", "בה", "ד'", "אמות", "לזה", "וד'", "אמות", "לזה", "הא", "יש", "בה", "כדי", "לזה", "וכדי", "לזה", "חולקין", "מאי", "לאו", "בכותל", "לא", "במסיפס", "בעלמא"]

def words : List String := paragraph13 ++ paragraph14
abbrev divisible (span : Nat) : Prop := ∃ a b : Nat, a + b = span ∧ 4 ≤ a ∧ 4 ≤ b

theorem textualCase  :
    ((words.drop 20).take 13 = ["אין", "חולקין", "את", "החצר", "עד", "שיהא", "בה", "ד'", "אמות", "לזה", "וד'", "אמות", "לזה"]) ∧
    (∀ n : Nat, divisible n ↔ 8 ≤ n) := by
  refine ⟨by decide, ?_⟩
  intro n; constructor
  · rintro ⟨a,b,e,h,k⟩; omega
  · intro h; exact ⟨4,n-4,by omega,by omega,by omega⟩

theorem consequence  :
    ((words.drop 13).take 3 = ["הזיקא", "דרבים", "שאני"] ∧
     (words.drop 33).take 14 = ["הא", "יש", "בה", "כדי", "לזה", "וכדי", "לזה", "חולקין", "מאי", "לאו", "בכותל", "לא", "במסיפס", "בעלמא"]) ∧
    (divisible 8 ∧ ¬ divisible (8-1)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · exact ⟨4,4,rfl,by decide,by decide⟩
  · rintro ⟨a,b,e,h,k⟩; omega

end Talmud.CourtyardDivisionAndPrivacyEvidence
