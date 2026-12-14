import VerifiedTalmud.Catalog
/-! 24b:6–7. Model the two rationales proposed to Rav Huna. For an unintended result, the proposed festival permission depends on which rationale is used. Only the unintended case distinguishes the proposed bases for extending the original permission. This is a comparison of hypotheses. -/
namespace Talmud.YoseFestivalRationale
open Catalog

def paragraph6 : List String := ["גמ׳", "אמר", "רב", "הלכה", "כרבי", "יוסי", "בן", "המשולם", "בעו", "מיניה", "מרב", "הונא", "כנגדו", "ביו\"ט", "מהו", "טעמא", "דרבי", "יוסי", "בן", "המשולם", "משום", "דקסבר", "תולש", "לאו", "היינו", "גוזז", "וביום", "טוב", "אסור", "דהוה", "ליה", "עוקר", "דבר", "מגידולו"]
def paragraph7 : List String := ["או", "דלמא", "בעלמא", "סבר", "רבי", "יוסי", "בן", "המשולם", "תולש", "היינו", "גוזז", "והיינו", "טעמא", "דשרי", "דהוה", "ליה", "דבר", "שאין", "מתכוין", "וביו\"ט", "דבר", "שאין", "מתכוין", "מותר"]

def words : List String := paragraph6 ++ paragraph7
abbrev festivalBasis (unintendedRationale unintended : Bool) := unintendedRationale && unintended

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  if p = «rav-huna» then decide ((words.drop 11).take 1 = ["הונא"]) else
  if p = «rabbi-yose-b-hameshullam» then decide ((words.drop 7).take 1 = ["המשולם"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 1).take 7 = ["אמר", "רב", "הלכה", "כרבי", "יוסי", "בן", "המשולם"] ∧
     (words.drop 8).take 4 = ["בעו", "מיניה", "מרב", "הונא"] ∧
     (words.drop 26).take 3 = ["וביום", "טוב", "אסור"]) ∧
    (festivalBasis r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 48).take 10 = ["דהוה", "ליה", "דבר", "שאין", "מתכוין", "וביו\"ט", "דבר", "שאין", "מתכוין", "מותר"]) ∧
    (festivalBasis true u ≠ festivalBasis false u ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.YoseFestivalRationale
