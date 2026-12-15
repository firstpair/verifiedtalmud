import VerifiedTalmud.Catalog
/-! 96b:4–5. Assume the earlier rental lacked the owner’s services and the later arrangement includes them. The proposal requires a change in status for displacement. The challenge allows a new rental itself to displace the earlier one. Neither proposed account is asserted as the conclusion. -/
namespace Talmud.DoesTheEarlierRentalContinue
open Catalog

def paragraph4 : List String := ["שואל", "הוי", "ואתיא", "שאלה", "בבעלים", "מפקעא", "שכירות", "שלא", "בבעלים", "או", "דלמא", "שוכר", "הוי", "ושכירות", "כדקיימא", "קיימא"]
def paragraph5 : List String := ["ומאי", "שנא", "דאי", "שואל", "הוי", "דאתי", "שאלה", "בבעלים", "מפקעא", "שכירות", "שלא", "בבעלים", "אי", "שוכר", "נמי", "הוי", "תיתי", "שכירות", "בבעלים", "תיפוק", "שכירות", "שלא", "בבעלים"]

def words : List String := paragraph4 ++ paragraph5
abbrev displaced (changeRequired borrower : Bool) := !changeRequired || borrower

theorem textualCase (b : Bool) :
    ((words.drop 0).take 9 = ["שואל", "הוי", "ואתיא", "שאלה", "בבעלים", "מפקעא", "שכירות", "שלא", "בבעלים"] ∧
     (words.drop 9).take 7 = ["או", "דלמא", "שוכר", "הוי", "ושכירות", "כדקיימא", "קיימא"]) ∧
    (displaced true b = false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 28).take 11 = ["אי", "שוכר", "נמי", "הוי", "תיתי", "שכירות", "בבעלים", "תיפוק", "שכירות", "שלא", "בבעלים"]) ∧
    (displaced true b ≠ displaced false b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DoesTheEarlierRentalContinue
