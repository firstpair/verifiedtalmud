import VerifiedTalmud.Catalog
/-! 16a:16. The flags record express statements of intent during successive sets. Silence leaves the underlying intention open. -/
namespace Talmud.RepeatedIntentionPuzzle
open Catalog

def words : List String := ["אמר", "רבא", "הכא", "במאי", "עסקי'", "כגון", "שפיגל", "בראשונה", "ושתק", "בשניה", "ופיגל", "בשלישית", "דאמרי'", "אי", "ס\"ד", "כל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה", "מיהדר", "פיגולי", "בשלישית", "למה", "לי"]

def named (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false
def reported (a b c : Bool) := a && !b && c

theorem pattern (a b c : Bool) :
    named «rava» = true ∧
    (words.drop 6).take 6 = ["שפיגל", "בראשונה", "ושתק", "בשניה", "ופיגל", "בשלישית"] ∧
    (reported a b c = true ↔ a = true ∧ b = false ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> decide

theorem third (a b : Bool) :
    named «rava» = true ∧
    (words.drop 22).take 5 = ["מיהדר", "פיגולי", "בשלישית", "למה", "לי"] ∧
    (reported a b false = false) := by
  cases a <;> cases b <;> decide

end Talmud.RepeatedIntentionPuzzle
