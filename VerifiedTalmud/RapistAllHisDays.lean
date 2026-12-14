import VerifiedTalmud.Catalog
/-! 5a:1–3. Rava holds that one who transgresses a Torah command is flogged; then the Israelite rapist who divorced should be flogged, yet he remarries her and is not. The first flag takes Rava’s view, the second says the verse commands him to take her back. “All his days” means: all his days he stands under the command to take her back, so the prohibition is remedied by a positive act and he is not flogged. On Abaye’s view he is not flogged in any case. -/
namespace Talmud.RapistAllHisDays
open Catalog

def paragraph1 : List String := ["מיתיבי", "אונס", "שגירש", "אם", "ישראל", "הוא", "מחזיר", "ואינו", "לוקה", "ואי", "אמרת", "כיון", "דעבר", "אמימרא", "דרחמנא", "לקי", "הא", "נמי", "לילקי", "תיובתא", "דרבא"]
def paragraph2 : List String := ["אמר", "לך", "שאני", "התם", "דאמר", "קרא", "(דברים", "כב,", "יט)", "כל", "ימיו", "כל", "ימיו", "בעמוד", "והחזיר"]
def paragraph3 : List String := ["ולאביי", "אי", "לאו", "דאמר", "רחמנא", "כל", "ימיו", "הוה", "אמינא", "איסורא", "הוא", "דעבד", "ליה", "אי", "בעי", "ליהדר", "ואי", "בעי", "לא", "ליהדר", "קמ\"ל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev lashed (ravaView remarriageCommand : Bool) : Bool := ravaView && !remarriageCommand

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 19).take 2 = ["תיובתא", "דרבא"]) else
  if p = «abaye» then decide ((words.drop 36).take 2 = ["ולאביי", "אי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 10 = ["ואי", "אמרת", "כיון", "דעבר", "אמימרא", "דרחמנא", "לקי", "הא", "נמי", "לילקי"]) ∧
    (lashed true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 30).take 6 = ["כל", "ימיו", "כל", "ימיו", "בעמוד", "והחזיר"]) ∧
    (lashed r true = false ∧ lashed false c = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.RapistAllHisDays
