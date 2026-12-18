import VerifiedTalmud.Catalog
/-! 82b:1. Use the aligned edition to resolve the unnamed sides from 82a:4. Assume the shared paid classification for ordinary mitzva custody in this proposed explanation. Rabbi Akiva retains it despite use. Rabbi Eliezer treats lending for personal use as self-interested. The Boolean selects Rabbi Akiva when true and Rabbi Eliezer otherwise. -/
namespace Talmud.TheLenderWhoUsesThePledge
open Catalog

def words : List String := ["במלוה", "צריך", "למשכון", "קמיפלגי", "מר", "סבר", "מצוה", "קא", "עביד", "שהלוהו", "והוי", "שומר", "שכר", "ומר", "סבר", "לאו", "מצוה", "קא", "עביד", "שלהנאתו", "מתכוין", "והוי", "שומר", "חנם"]

def context82ap4 : List String := ["אי", "הכי", "קמה", "לה", "מתני'", "דלא", "כרבי", "עקיבא", "אלא", "מחוורתא", "מתני'", "דלא", "כר'", "אליעזר"]
abbrev paid2126 (akiva needsUse : Bool) := !needsUse || akiva
def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context82ap4.drop 6).take 2 = ["כרבי", "עקיבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context82ap4.drop 12).take 2 = ["כר'", "אליעזר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["במלוה", "צריך", "למשכון", "קמיפלגי"] ∧
     (words.drop 6).take 7 = ["מצוה", "קא", "עביד", "שהלוהו", "והוי", "שומר", "שכר"]) ∧
    (paid2126 true u ≠ paid2126 false u ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a u : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 11 = ["ומר", "סבר", "לאו", "מצוה", "קא", "עביד", "שלהנאתו", "מתכוין", "והוי", "שומר", "חנם"]) ∧
    (paid2126 a u = false ↔ a = false ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases u <;> decide

end Talmud.TheLenderWhoUsesThePledge
