import VerifiedTalmud.Catalog
/-! 39a:17. Test a constant outcome against both categories in Rabbi Elazar’s baraita. Vary only repentance, the distinction supplied in the interpretation. -/
namespace Talmud.ReconcilingClearingAndNotClearing
open Catalog

def words : List String := ["ההוא", "מיבעי", "ליה", "לכדרבי", "אלעזר", "דתניא", "רבי", "אלעזר", "אומר", "אי", "אפשר", "לומר", "ונקה", "שכבר", "נאמר", "לא", "ינקה", "א\"א", "לומר", "לא", "ינקה", "שכבר", "נאמר", "ונקה", "הא", "כיצד", "מנקה", "הוא", "לשבים", "ואינו", "מנקה", "לשאינן", "שבים"]

abbrev clears (repented : Bool) := repented

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 6).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 9).take 15 = ["אי", "אפשר", "לומר", "ונקה", "שכבר", "נאמר", "לא", "ינקה", "א\"א", "לומר", "לא", "ינקה", "שכבר", "נאמר", "ונקה"]) ∧
    (¬ (c = clears true ∧ c = clears false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 26).take 7 = ["מנקה", "הוא", "לשבים", "ואינו", "מנקה", "לשאינן", "שבים"]) ∧
    (clears a ≠ clears b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ReconcilingClearingAndNotClearing
