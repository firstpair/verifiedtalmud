import VerifiedTalmud.Catalog
/-! 91b:20–21. Kind 2 is cattle, whose wine libation is half a hin, six log, at any age. For sheep the libation changes only between a yearling lamb, three log, and a ram, four log. -/
namespace Talmud.LibationsByKindNotAge
open Catalog

def paragraph20 : List String := ["(במדבר", "טו,", "יא)", "ככה", "יעשה", "לשור", "האחד", "או", "לאיל", "האחד", "או", "לשה", "בכבשים", "או", "בעזים", "לשור", "האחד", "מה", "תלמוד", "לאמר", "לפי", "שמצינו", "שחלק", "הכתוב", "בין", "נסכי", "איל", "לנסכי", "כבש", "יכול", "נחלק", "בין", "נסכי", "פר", "לנסכי", "עגל", "תלמוד", "לאמר", "לשור", "האחד"]
def paragraph21 : List String := ["או", "לאיל", "מה", "תלמוד", "לאמר", "לפי", "שמצינו", "שחלק", "הכתוב", "בין", "נסכי", "בן", "שנה", "לנסכי", "בן", "שתים", "יכול", "נחלק", "בין", "נסכי", "בן", "שתים", "לנסכי", "בן", "שלש", "תלמוד", "לאמר", "או", "לאיל", "האחד"]

def words : List String := paragraph20 ++ paragraph21
abbrev wineLogs (kind age : Nat) : Nat := if kind = 2 then 6 else if age ≥ 2 then 4 else 3

theorem textualCase  :
    ((words.drop 29).take 7 = ["יכול", "נחלק", "בין", "נסכי", "פר", "לנסכי", "עגל"]) ∧
    (wineLogs 2 1 = wineLogs 2 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 56).take 9 = ["יכול", "נחלק", "בין", "נסכי", "בן", "שתים", "לנסכי", "בן", "שלש"]) ∧
    (wineLogs 1 2 = wineLogs 1 3 ∧ wineLogs 1 1 ≠ wineLogs 1 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LibationsByKindNotAge
