import VerifiedTalmud.Catalog
/-! 14b:4–6. If the reason is only that it was not specified, he receives it. If it looks like interest because the seller had no land, he does not. Rav Huna wavered. He receives his money but not the improvement even when it was specified. Rava then objects to Rav Naḥman. -/
namespace Talmud.ImprovementSpecified
open Catalog

def paragraph4 : List String := ["בעו", "מיניה", "מרב", "הונא", "פירש", "לו", "את", "השבח", "מהו", "טעמא", "דשמואל", "משום", "דלא", "פירש", "שבחא", "והכא", "הא", "פירש", "לה", "או", "דלמא", "טעמיה", "דשמואל", "כיון", "דלית", "ליה", "קרקע", "מחזי", "כרבית", "א\"ל", "אין", "ולאו", "ורפיא", "בידיה"]
def paragraph5 : List String := ["איתמר", "אמר", "רב", "נחמן", "אמר", "שמואל", "מעות", "יש", "לו", "שבח", "אין", "לו", "אע\"פ", "שפירש", "לו", "את", "השבח", "מאי", "טעמא", "כיון", "דקרקע", "אין", "לו", "שכר", "מעותיו", "עומד", "ונוטל"]
def paragraph6 : List String := ["איתיביה", "רבא", "לרב", "נחמן", "אין", "מוציאין", "לאכילת", "פירות", "ולשבח", "קרקעות", "ולמזון", "האשה", "והבנות", "מנכסים", "משועבדים", "מפני", "תיקון", "העולם"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev getsImprovement (hasLand specified looksLikeInterest : Bool) := hasLand || (specified && !looksLikeInterest)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 2 = ["מרב", "הונא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["דשמואל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 36).take 4 = ["רב", "נחמן", "אמר", "שמואל"]) else
  if p = «rava» then decide ((words.drop 62).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["פירש", "לו", "את", "השבח", "מהו"]) ∧
    (getsImprovement false true n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 6 = ["מעות", "יש", "לו", "שבח", "אין", "לו"]) ∧
    (getsImprovement false s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ImprovementSpecified
