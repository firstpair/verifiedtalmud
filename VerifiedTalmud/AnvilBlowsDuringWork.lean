import VerifiedTalmud.Catalog
/-! 102b:1. Rabban Shimon ben Gamliel counts a constructive blow during work. The first flag records independent qualification under the enduring work test. Hold the act fixed and compare its classification during and outside the work. -/
namespace Talmud.AnvilBlowsDuringWork
open Catalog

def words : List String := ["מתני׳", "הבונה", "כמה", "יבנה", "ויהא", "חייב", "הבונה", "כל", "שהוא", "והמסתת", "והמכה", "בפטיש", "ובמעצד", "הקודח", "כל", "שהוא", "חייב", "זה", "הכלל", "כל", "העושה", "מלאכה", "ומלאכתו", "מתקיימת", "בשבת", "חייב", "(וכן)", "רשב\"ג", "אומר", "אף", "המכה", "בקורנס", "על", "הסדן", "בשעת", "מלאכה", "חייב", "מפני", "שהוא", "כמתקן", "מלאכה:"]

abbrev labor2088 (lasting anvil duringWork : Bool) := lasting || (anvil && duringWork)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 27).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (l a w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 19).take 7 = ["כל", "העושה", "מלאכה", "ומלאכתו", "מתקיימת", "בשבת", "חייב"] ∧
     (words.drop 29).take 8 = ["אף", "המכה", "בקורנס", "על", "הסדן", "בשעת", "מלאכה", "חייב"]) ∧
    (labor2088 l a w ≠ l ↔ l = false ∧ a = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> cases w <;> decide

theorem consequence (l a : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 34).take 7 = ["בשעת", "מלאכה", "חייב", "מפני", "שהוא", "כמתקן", "מלאכה:"]) ∧
    (labor2088 l a true ≠ labor2088 l a false ↔ a = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

end Talmud.AnvilBlowsDuringWork
