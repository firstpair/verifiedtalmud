import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:1. The opening at 11b names Rabbi Eliezer visiting Rabbi Yosei ben Perida. Count the two posts in this incident, leaving broader alleyway rules aside. The disciple raises closure as an objection. His teacher’s reply accepts that consequence. Contrast accepting closure with requiring the opening to remain clear. -/
namespace Talmud.TheSecondPostAtOvelin
open Catalog

def words : List String := ["לאובלין", "ומצאו", "שיושב", "במבוי", "שאין", "לו", "אלא", "לחי", "אחד", "אמר", "לו", "בני", "עשה", "לחי", "אחר", "אמר", "לו", "וכי", "לסותמו", "אני", "צריך", "א\"ל", "יסתם", "ומה", "בכך"]

abbrev meets1567 (posts : Nat) (allowClosure closed : Bool) := 2 ≤ posts ∧ (closed = true → allowClosure = true)
def inPassage (p : Person) : Bool := [«rabbi-eliezer-b-hyrcanus»,«rabbi-yosei-b-perida»].contains p

theorem textualCase (n : Nat) (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yosei-b-perida» = true ∧
     (words.drop 2).take 7 = ["שיושב", "במבוי", "שאין", "לו", "אלא", "לחי", "אחד"] ∧
     (words.drop 11).take 4 = ["בני", "עשה", "לחי", "אחר"]) ∧
    (meets1567 (1 + n) true c ↔ 1 ≤ n) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [meets1567] <;> omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yosei-b-perida» = true ∧
     (words.drop 17).take 8 = ["וכי", "לסותמו", "אני", "צריך", "א\"ל", "יסתם", "ומה", "בכך"]) ∧
    ((meets1567 n true true ∧ ¬ meets1567 n false true) ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [meets1567]

end Talmud.TheSecondPostAtOvelin
