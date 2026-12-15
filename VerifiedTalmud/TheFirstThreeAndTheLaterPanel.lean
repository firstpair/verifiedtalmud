import VerifiedTalmud.Catalog
/-! 71a:22–23. Assume distinct members and count the original judges within the twenty-three. Track the continuity requirement separately from total panel size. -/
namespace Talmud.TheFirstThreeAndTheLaterPanel
open Catalog

def paragraph22 : List String := ["מתרין", "בו", "בפני", "שלשה", "ומלקין", "אותו", "חזר", "וקלקל", "נדון", "בעשרים", "ושלשה", "ואינו", "נסקל", "עד", "שיהו", "שם", "שלשה", "הראשונים", "שנאמר", "בננו", "זה", "זהו", "שלקה", "בפניכם:"]
def paragraph23 : List String := ["גמ׳", "שמעת", "מינה", "בעינן", "קרא", "כדכתיב", "שאני", "הכא"]

def words : List String := paragraph22 ++ paragraph23
abbrev complete (size returning : Nat) : Prop := size = 23 ∧ returning = 3

theorem textualCase (others : Nat) :
    ((words.drop 8).take 3 = ["נדון", "בעשרים", "ושלשה"] ∧
     (words.drop 13).take 5 = ["עד", "שיהו", "שם", "שלשה", "הראשונים"]) ∧
    (complete (3 + others) 3 ↔ others = 20) := by
  refine ⟨by decide, ?_⟩
  unfold complete
  omega

theorem consequence (returned : Nat) :
    ((words.drop 11).take 7 = ["ואינו", "נסקל", "עד", "שיהו", "שם", "שלשה", "הראשונים"] ∧
     (words.drop 21).take 3 = ["זהו", "שלקה", "בפניכם:"]) ∧
    (returned < 3 → ¬ complete 23 returned) := by
  refine ⟨by decide, ?_⟩
  unfold complete
  omega

end Talmud.TheFirstThreeAndTheLaterPanel
