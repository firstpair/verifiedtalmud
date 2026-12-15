import VerifiedTalmud.Catalog
/-! 87a:12–15. Hold ordinary eligibility fixed and separate a pending levirate bond and living offspring. Assume no pregnancy or other child and no pending bond. The initial exemption persists while current offspring control return. -/
namespace Talmud.ReturningToThePriestlyHousehold
open Catalog

def paragraph12 : List String := ["בת", "כהן", "שניסת", "לישראל", "וכו':", "ת\"ר", "ושבה", "אל", "בית", "אביה", "פרט", "לשומרת", "יבם", "כנעוריה", "פרט", "למעוברת"]
def paragraph13 : List String := ["והלא", "דין", "הוא", "ומה", "במקום", "שלא", "עשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לפוטרה", "מן", "הייבום", "עשה", "עובר", "כילוד"]
def paragraph14 : List String := ["מקום", "שעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לפוסלה", "מן", "התרומה", "אינו", "דין", "שנעשה", "עובר", "כילוד"]
def paragraph15 : List String := ["לא", "מה", "לי", "עשה", "עובר", "כילוד", "לענין", "ייבום", "שהרי", "עשה", "מתים", "כחיים", "נעשה", "עובר", "כילוד", "לענין", "תרומה", "שלא", "עשה", "מתים", "כחיים", "ת\"ל", "כנעוריה", "פרט", "למעוברת"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev mayReturn (awaiting pregnant livingChild : Bool) := !awaiting && !pregnant && !livingChild
abbrev exemptLevirate (atDeath pregnant : Bool) := atDeath || pregnant

theorem textualCase (a l : Bool) :
    ((words.drop 6).take 10 = ["ושבה", "אל", "בית", "אביה", "פרט", "לשומרת", "יבם", "כנעוריה", "פרט", "למעוברת"]) ∧
    (mayReturn a true l ≠ mayReturn a false l ↔ a = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

theorem consequence (living : Bool) :
    ((words.drop 59).take 4 = ["שהרי", "עשה", "מתים", "כחיים"] ∧
     (words.drop 66).take 6 = ["לענין", "תרומה", "שלא", "עשה", "מתים", "כחיים"]) ∧
    (exemptLevirate true false = true ∧ (mayReturn false false living = true ↔ living = false)) := by
  refine ⟨by decide, ?_⟩
  cases living <;> decide

end Talmud.ReturningToThePriestlyHousehold
