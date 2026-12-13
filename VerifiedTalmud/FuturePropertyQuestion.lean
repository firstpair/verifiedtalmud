import VerifiedTalmud.Catalog
/-! 20b:9. Two pairs of interlocutors identify a single opinion. -/
namespace Talmud.FuturePropertyQuestion
open Catalog

def words : List String := ["איכא", "דאמרי", "אמר", "ליה", "רב", "פפא", "לאביי", "ואמרי", "לה", "רמי", "בר", "חמא", "לרב", "חסדא", "כמאן", "כרבי", "מאיר", "דאמר", "אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם", "אמר", "ליה", "ואלא", "כמאן"]

def question (a b : Person) : Option Person :=
  if (a,b) ∈ [(«rav-pappa»,«abaye»),(«rami-b-hama»,«rav-chisda»)] then some «rabbi-meir» else none
theorem versions : question «rav-pappa» «abaye» = some «rabbi-meir» ∧ question «rami-b-hama» «rav-chisda» = some «rabbi-meir» ∧
    (words.drop 20).take 4 = ["דבר","שלא","בא","לעולם"] := by decide
theorem attribution (a b c : Person) : question a b = some c ↔
    ((a = «rav-pappa» ∧ b = «abaye») ∨ (a = «rami-b-hama» ∧ b = «rav-chisda»)) ∧ c = «rabbi-meir» := by
  unfold question
  simp
  grind

end Talmud.FuturePropertyQuestion
