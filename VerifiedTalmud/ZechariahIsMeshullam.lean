import VerifiedTalmud.Catalog
/-! 23a:10–11. Zechariah and Meshullam are one person with two names, so seven names count as six readers. Zechariah and Meshullam here are Ezra’s companions, not catalog persons. The first flag marks a woman reader and the second the rule of respect for the congregation. All count toward the seven, but under that rule a woman does not read. -/
namespace Talmud.ZechariahIsMeshullam
open Catalog

def paragraph10 : List String := ["הני", "שבעה", "הוו", "היינו", "זכריה", "היינו", "משלם", "ואמאי", "קראו", "משלם", "דמישלם", "בעובדיה"]
def paragraph11 : List String := ["ת\"ר", "הכל", "עולין", "למנין", "שבעה", "ואפילו", "קטן", "ואפילו", "אשה", "אבל", "אמרו", "חכמים", "אשה", "לא", "תקרא", "בתורה", "מפני", "כבוד", "צבור"]

def words : List String := paragraph10 ++ paragraph11
abbrev leftCount (names repeated : Nat) : Nat := names - repeated
abbrev mayRead (woman dignityRule : Bool) := !(woman && dignityRule)

theorem textualCase (n : Nat) :
    ((words.drop 3).take 4 = ["היינו", "זכריה", "היינו", "משלם"]) ∧
    (leftCount 7 1 = 6 ∧ leftCount n 0 = n) := by
  refine ⟨by decide, ?_⟩
  unfold leftCount
  omega

theorem consequence (w d : Bool) :
    ((words.drop 24).take 7 = ["אשה", "לא", "תקרא", "בתורה", "מפני", "כבוד", "צבור"]) ∧
    (mayRead true true = false ∧ mayRead false d = true ∧ mayRead w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.ZechariahIsMeshullam
