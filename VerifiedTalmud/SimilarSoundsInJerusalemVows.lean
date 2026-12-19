import VerifiedTalmud.Catalog
/-! 1:4:3. Restrict the vocabulary to the listed forms. All four expressions with the word for a flute remain ineffective for either following clause. For the affirmative clause compare the two spellings of ordinary food exactly as transmitted. The prefixed form is restrictive while the bare one is permitted. -/
namespace Talmud.SimilarSoundsInJerusalemVows
open Catalog

def words : List String := ["חָלִיל", "הֶחָלִיל", "לְחַלִיל", "בֶּחָלִיל.", "בֵּין", "שֶׁאוֹכַל", "לָךְ", "בֵּין", "שֶׁלֹּא", "אוֹכַל", "לָךְ.", "מוּתָּר.", "לָחוּלִין", "שֶׁאוֹכַל", "לָךְ.", "אָסוּר.", "חוּלִין", "שֶׁאוֹכַל", "לָךְ.", "מוּתָּר."]

def restricts (form : String) (_negative : Bool) := form == "לחולין"

theorem textualCase (neg : Bool) :
    ((words.drop 0).take 4 = ["חָלִיל", "הֶחָלִיל", "לְחַלִיל", "בֶּחָלִיל."] ∧
     (words.drop 4).take 7 = ["בֵּין", "שֶׁאוֹכַל", "לָךְ", "בֵּין", "שֶׁלֹּא", "אוֹכַל", "לָךְ."]) ∧
    (restricts "חליל" neg = false ∧ restricts "החליל" neg = false ∧ restricts "לחליל" neg = false ∧ restricts "בחליל" neg = false) := by
  refine ⟨by decide, ?_⟩
  cases neg <;> decide

theorem consequence  :
    ((words.drop 12).take 4 = ["לָחוּלִין", "שֶׁאוֹכַל", "לָךְ.", "אָסוּר."] ∧
     (words.drop 16).take 4 = ["חוּלִין", "שֶׁאוֹכַל", "לָךְ.", "מוּתָּר."]) ∧
    (restricts "לחולין" false = true ∧ restricts "חולין" false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SimilarSoundsInJerusalemVows
