import VerifiedTalmud.Catalog
/-! 17b:14–15. Let r be the time needed to recite and w the time before they reach the row. The flag marks the inner row. -/
namespace Talmud.MournersRowAndShema
open Catalog

def paragraph14 : List String := ["קברו", "את", "המת", "וחזרו", "אם", "יכולין", "להתחיל", "ולגמור", "עד", "שלא", "יגיעו", "לשורה", "יתחילו", "ואם", "לאו", "לא", "יתחילו"]
def paragraph15 : List String := ["העומדים", "בשורה", "הפנימיים", "פטורים", "והחיצונים", "חייבים", "(נשים", "ועבדים", "וקטנים", "פטורים", "מק\"ש", "ומן", "התפילין", "וחייבין", "בתפלה", "ובמזוזה", "ובברכת", "המזון):"]

def words : List String := paragraph14 ++ paragraph15
abbrev exempt (inner : Bool) := inner

theorem textualCase (r w : Nat) :
    ((words.drop 4).take 9 = ["אם", "יכולין", "להתחיל", "ולגמור", "עד", "שלא", "יגיעו", "לשורה", "יתחילו"]) ∧
    (r ≤ w → ¬ w < r) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i : Bool) :
    ((words.drop 19).take 4 = ["הפנימיים", "פטורים", "והחיצונים", "חייבים"]) ∧
    (exempt i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.MournersRowAndShema
