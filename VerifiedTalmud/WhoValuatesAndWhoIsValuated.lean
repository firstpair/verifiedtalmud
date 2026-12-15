import VerifiedTalmud.Catalog
/-! 2a:2–3. They vow and take vows of valuation but are not valuated, since only a definite male or a definite female is valuated. The flag marks definite sex. They are valuated but neither vow nor take vows of valuation, since they lack understanding. The flag marks understanding. -/
namespace Talmud.WhoValuatesAndWhoIsValuated
open Catalog

def paragraph2 : List String := ["טומטום", "ואנדרוגינוס", "נודרין", "ונידרין", "ומעריכין", "אבל", "לא", "נערכין", "שאינו", "נערך", "אלא", "הזכר", "ודאי", "ונקבה", "ודאית"]
def paragraph3 : List String := ["חרש", "שוטה", "וקטן", "נידרין", "ונערכין", "אבל", "לא", "נודרין", "ולא", "מעריכין", "מפני", "שאין", "בהם", "דעת:"]

def words : List String := paragraph2 ++ paragraph3
abbrev valuated (definiteSex : Bool) : Bool := definiteSex
abbrev vows (hasUnderstanding : Bool) : Bool := hasUnderstanding

theorem textualCase (s : Bool) :
    ((words.drop 8).take 7 = ["שאינו", "נערך", "אלא", "הזכר", "ודאי", "ונקבה", "ודאית"]) ∧
    (valuated false = false ∧ valuated true = true ∧ valuated s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    ((words.drop 18).take 5 = ["נידרין", "ונערכין", "אבל", "לא", "נודרין"]) ∧
    (vows false = false ∧ vows true = true ∧ vows d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhoValuatesAndWhoIsValuated
