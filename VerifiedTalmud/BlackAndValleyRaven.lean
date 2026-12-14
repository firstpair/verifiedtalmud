import VerifiedTalmud.Catalog
/-! 63a:12–13. Count the raven itself and the two birds that the verse adds. A true flag marks the valley raven, which the passage calls white. -/
namespace Talmud.BlackAndValleyRaven
open Catalog

def paragraph12 : List String := ["ת\"ר", "עורב", "זה", "עורב", "את", "כל", "העורב", "להביא", "עורב", "העמקי", "למינו", "להביא", "עורב", "הבא", "בראשי", "יונים"]
def paragraph13 : List String := ["אמר", "מר", "עורב", "זה", "עורב", "אטו", "קמן", "קאי", "אלא", "אימא", "עורב", "זה", "עורב", "אוכמא", "וכן", "הוא", "אומר", "(שיר", "השירים", "ה,", "יא)", "קווצותיו", "תלתלים", "שחורות", "כעורב", "העמקי", "חיוורא", "וכן", "הוא", "אומר", "(ויקרא", "יג,", "כה)", "ומראהו", "עמוק", "מן", "העור", "כמראה", "חמה", "העמוקה", "מן", "הצל"]

def words : List String := paragraph12 ++ paragraph13
abbrev black (valley : Bool) := !valley

theorem textualCase (base added : Nat) :
    ((words.drop 7).take 3 = ["להביא", "עורב", "העמקי"] ∧
     (words.drop 11).take 5 = ["להביא", "עורב", "הבא", "בראשי", "יונים"]) ∧
    (base = 1 → added = 2 → base + added = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v : Bool) :
    ((words.drop 26).take 4 = ["עורב", "זה", "עורב", "אוכמא"] ∧
     (words.drop 41).take 2 = ["העמקי", "חיוורא"]) ∧
    (black v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BlackAndValleyRaven
