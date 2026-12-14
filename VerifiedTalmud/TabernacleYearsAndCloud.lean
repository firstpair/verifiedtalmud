import VerifiedTalmud.Catalog
/-! 29a:2. Number the years from the exodus. Moses made it in the first and set it up in the next. Let L be the length of the first month, twenty-nine or thirty days. Count from the first of the first month to the twentieth of the second. -/
namespace Talmud.TabernacleYearsAndCloud
open Catalog

def words : List String := ["בתשעה", "באב", "נגזר", "על", "אבותינו", "שלא", "יכנסו", "לארץ", "מנלן", "דכתיב", "(שמות", "מ,", "יז)", "ויהי", "בחדש", "הראשון", "בשנה", "השנית", "באחד", "לחדש", "הוקם", "המשכן", "ואמר", "מר", "שנה", "ראשונה", "עשה", "משה", "את", "המשכן", "שניה", "הקים", "משה", "את", "המשכן", "ושלח", "מרגלים", "וכתיב", "(במדבר", "י,", "יא)", "ויהי", "בשנה", "השנית", "בחדש", "השני", "בעשרים", "בחדש", "נעלה", "הענן", "מעל", "משכן", "העדות"]

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 27).take 1 = ["משה"]) else
  false

theorem textualCase (m e : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 24).take 11 = ["שנה", "ראשונה", "עשה", "משה", "את", "המשכן", "שניה", "הקים", "משה", "את", "המשכן"]) ∧
    (m = 1 → e = m + 1 → e = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (L : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 44).take 4 = ["בחדש", "השני", "בעשרים", "בחדש"]) ∧
    ((L = 29 ∨ L = 30) → 48 ≤ L + 19 ∧ L + 19 ≤ 49) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TabernacleYearsAndCloud
