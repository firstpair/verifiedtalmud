import VerifiedTalmud.Catalog
/-! 24a:1–2. Count only explicit verses sharing the consequence under discussion. Test the position that already blocks inference at two. Adding the third instance blocks extension even on the permissive reading of two. -/
namespace Talmud.TheWineVerseAsThirdInstance
open Catalog

def paragraph1 : List String := ["וכל", "שני", "כתובים", "הבאין", "כאחד", "אין", "מלמדין"]
def paragraph2 : List String := ["ולמאן", "דאמר", "מלמדין", "שתויי", "יין", "הוה", "ליה", "שלישי", "ושלשה", "לד\"ה", "אין", "מלמדין:"]

def words : List String := paragraph1 ++ paragraph2
inductive Count where | two | three deriving DecidableEq
abbrev extendRule (allowsTwo : Bool) (n : Count) := allowsTwo && decide (n = .two)

theorem textualCase (t : Bool) :
    ((words.drop 0).take 7 = ["וכל", "שני", "כתובים", "הבאין", "כאחד", "אין", "מלמדין"]) ∧
    (extendRule false (if t then .two else .three) = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    ((words.drop 10).take 9 = ["שתויי", "יין", "הוה", "ליה", "שלישי", "ושלשה", "לד\"ה", "אין", "מלמדין:"]) ∧
    (extendRule a .two ≠ extendRule a .three ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheWineVerseAsThirdInstance
