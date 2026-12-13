import VerifiedTalmud.Catalog
/-! 46b:6. TEXT Contrasting premises in Abaye’s question to Rava. -/
namespace Talmud.LambQuestion
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "לרבא", "מאי", "שנא", "שני", "כבשים", "דמקדשי", "לחם", "ומעכבי", "ומאי", "שנא", "שבעה", "כבשים", "ופר", "ואילים", "דלא", "מקדשי", "לחם", "ולא", "מעכבי"]

def asks (p q : Person) := p = «abaye» ∧ q = «rava» ∧ words[2]? = some "אביי" ∧ words[3]? = some "לרבא"
theorem groups : asks «abaye» «rava» ∧ words[6]? = some "שני" ∧ words[13]? = some "שבעה" ∧
    words[7]? = words[14]? ∧ words[9]? = words[19]? := by unfold asks; decide

theorem negatives : asks «abaye» «rava» ∧ (words.drop 17) = ["דלא","מקדשי","לחם","ולא","מעכבי"] ∧
    (words.drop 8).take 3 = ["דמקדשי","לחם","ומעכבי"] := by unfold asks; decide

end Talmud.LambQuestion
