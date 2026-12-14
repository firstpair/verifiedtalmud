import VerifiedTalmud.Catalog
/-! 113b:8–9. The first flag marks a woman who can guard her bill of divorce, the second one who can take care of herself. By Torah law the first suffices; the Sages also require the second, so that she is not treated as ownerless property. Abaye notes that “never” is said only of the husband who became an imbecile, whose bar is from the Torah; the wife’s bar is rabbinic. The first flag marks a sane husband, the second a wife able to guard the bill: an insane husband can never divorce. -/
namespace Talmud.GuardingTheBillButNotHerself
open Catalog

def paragraph8 : List String := ["לא", "צריכא", "דיודעת", "לשמור", "גיטה", "ואינה", "יודעת", "לשמור", "עצמה", "דבר", "תורה", "שוטה", "מתגרשת", "דהא", "יודעת", "לשמור", "גיטה", "ואמור", "רבנן", "לא", "ליפקא", "שלא", "ינהגו", "בה", "מנהג", "הפקר"]
def paragraph9 : List String := ["אמר", "אביי", "דיקא", "נמי", "דקתני", "גבי", "דידה", "נשתטית", "לא", "יוציא", "וגבי", "דידיה", "לא", "יוציא", "עולמית", "מאי", "שנא", "הכא", "דקתני", "עולמית", "ומאי", "שנא", "התם", "דלא", "קתני", "עולמית", "אלא", "שמע", "מינה", "הא", "דאורייתא", "הא", "דרבנן:"]

def words : List String := paragraph8 ++ paragraph9
abbrev torahValid (guardsGet : Bool) := guardsGet
abbrev rabbinicValid (guardsGet guardsSelf : Bool) := guardsGet && guardsSelf
abbrev canDivorce (husbandSane wifeGuardsGet : Bool) := husbandSane && wifeGuardsGet

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 26).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 8 = ["דבר", "תורה", "שוטה", "מתגרשת", "דהא", "יודעת", "לשמור", "גיטה"]) ∧
    ((torahValid g = true ∧ rabbinicValid g s = false) ↔ (g = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 38).take 3 = ["לא", "יוציא", "עולמית"]) ∧
    (canDivorce false w = false ∧ canDivorce true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.GuardingTheBillButNotHerself
