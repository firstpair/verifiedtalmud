import VerifiedTalmud.Catalog
/-! 106b:11. Three questions about Doeg’s learning. Three hundred on a tower floating in the air. -/
namespace Talmud.WhereIsHeThatCounts
open Catalog

def words : List String := ["וא\"ר", "יצחק", "מאי", "דכתיב", "(ישעיהו", "לג,", "יח)", "איה", "סופר", "איה", "שוקל", "איה", "סופר", "את", "המגדלים", "איה", "סופר", "כל", "אותיות", "שבתורה", "איה", "שוקל", "ששוקל", "כל", "קלים", "וחמורים", "שבתורה", "איה", "סופר", "את", "המגדלים", "שהיה", "סופר", "שלש", "מאות", "הלכות", "פסוקות", "במגדל", "הפורח", "באויר"]

abbrev questions2476 : List String := ["letters","a fortiori","towers"]
abbrev laws2476 : Nat := 300

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 2 = ["וא\"ר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 7).take 8 = ["איה", "סופר", "איה", "שוקל", "איה", "סופר", "את", "המגדלים"]) ∧
    (questions2476.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 31).take 9 = ["שהיה", "סופר", "שלש", "מאות", "הלכות", "פסוקות", "במגדל", "הפורח", "באויר"]) ∧
    (laws2476 = 300) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereIsHeThatCounts
