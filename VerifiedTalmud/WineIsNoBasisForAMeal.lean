import VerifiedTalmud.Catalog
/-! 35b:20–21. The first flag marks basing a meal on it, the second that people commonly do so. People do not base meals on wine. Until Elijah comes to rule on it, his intention is set aside against everyone else’s practice. -/
namespace Talmud.WineIsNoBasisForAMeal
open Catalog

def paragraph20 : List String := ["אי", "הכי", "נבריך", "עליה", "שלש", "ברכות", "לא", "קבעי", "אינשי", "סעודתייהו", "עלויה"]
def paragraph21 : List String := ["א\"ל", "רב", "נחמן", "בר", "יצחק", "לרבא", "אי", "קבע", "עלויה", "סעודתיה", "מאי", "א\"ל", "לכשיבא", "אליהו", "ויאמר", "אי", "הויא", "קביעותא", "השתא", "מיהא", "בטלה", "דעתו", "אצל", "כל", "אדם:"]

def words : List String := paragraph20 ++ paragraph21
abbrev graceOverWine (basedMeal commonPractice : Bool) : Bool := basedMeal && commonPractice

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 12).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rava» then decide ((words.drop 16).take 1 = ["לרבא"]) else
  if p = «elijah» then decide ((words.drop 24).take 1 = ["אליהו"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 6).take 5 = ["לא", "קבעי", "אינשי", "סעודתייהו", "עלויה"]) ∧
    (graceOverWine b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 29).take 6 = ["השתא", "מיהא", "בטלה", "דעתו", "אצל", "כל"]) ∧
    (graceOverWine true false = false ∧ graceOverWine true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineIsNoBasisForAMeal
