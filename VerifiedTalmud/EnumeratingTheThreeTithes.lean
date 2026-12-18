import VerifiedTalmud.Catalog
/-! 5a:1–2. Compare one count for any occurrence with a separate count for each of the three listed categories. This models the question before the resolution. Track grain, wine and oil separately under the proposed force of the repeated list. Assume at most one count per category. -/
namespace Talmud.EnumeratingTheThreeTithes
open Catalog

def paragraph1 : List String := ["כתב", "רחמנא", "לא", "תוכל", "לאוקמה", "בלאו"]
def paragraph2 : List String := ["ועדיין", "לאו", "שבכללות", "הוא", "אם", "כן", "נימא", "קרא", "לא", "תוכל", "לאכלם", "בשעריך", "מעשר", "דגנך", "תירושך", "ויצהרך", "למ\"ל", "ליחודי", "אכילה", "דכל", "חד", "וחד"]

def words : List String := paragraph1 ++ paragraph2
abbrev separate1916 (a b c : Bool) := a.toNat + b.toNat + c.toNat

theorem textualCase (a b c : Bool) :
    ((words.drop 2).take 4 = ["לא", "תוכל", "לאוקמה", "בלאו"] ∧
     (words.drop 6).take 4 = ["ועדיין", "לאו", "שבכללות", "הוא"]) ∧
    (separate1916 a b c ≠ (a || b || c).toNat ↔ (a && b || a && c || b && c) = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b c : Bool) :
    ((words.drop 18).take 4 = ["מעשר", "דגנך", "תירושך", "ויצהרך"] ∧
     (words.drop 23).take 5 = ["ליחודי", "אכילה", "דכל", "חד", "וחד"]) ∧
    (separate1916 a b c = 3 ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.EnumeratingTheThreeTithes
