import VerifiedTalmud.Catalog
/-! 22b:10. Read the two numerical transitions as repeated doubling of the same initial count. The other pair mentioned next is counted separately. Compare only the handle length and width as textual measures. Converting each handbreadth to the same unit preserves their equality. -/
namespace Talmud.CountingTheDoublings
open Catalog

def words : List String := ["מתני׳", "כיצד", "מלקין", "אותו", "כופה", "שתי", "ידיו", "על", "העמוד", "הילך", "והילך", "וחזן", "הכנסת", "אוחז", "בבגדיו", "אם", "נקרעו", "נקרעו", "ואם", "נפרמו", "נפרמו", "עד", "שהוא", "מגלה", "את", "לבו", "והאבן", "נתונה", "מאחריו", "חזן", "הכנסת", "עומד", "עליו", "ורצועה", "בידו", "של", "עגל", "כפולה", "אחד", "לשנים", "ושנים", "לארבעה", "ושתי", "רצועות", "של", "חמור", "עולות", "ויורדות", "בה", "ידה", "טפח", "ורחבה", "טפח", "וראשה", "מגעת", "על", "פי", "כריסו"]

def doubled (n : Nat) := n+n
def lengthAndWidth (unit : Nat) := (unit,unit)

theorem textualCase (n : Nat) :
    ((words.drop 37).take 5 = ["כפולה", "אחד", "לשנים", "ושנים", "לארבעה"]) ∧
    (doubled (doubled n) = 4*n ∧ doubled (doubled 1) = 4) := by
  refine ⟨by decide, ?_⟩
  unfold doubled
  omega

theorem consequence (u : Nat) :
    ((words.drop 49).take 4 = ["ידה", "טפח", "ורחבה", "טפח"]) ∧
    ((lengthAndWidth u).1 = (lengthAndWidth u).2 ∧ (lengthAndWidth u).1 + (lengthAndWidth u).2 = 2*u) := by
  refine ⟨by decide, ?_⟩
  simp [lengthAndWidth]
  omega

end Talmud.CountingTheDoublings
