import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 93a:2–3. The flag marks the questioner. Rava asked Rabba bar Mari, who answered from Lot, who went with Abram and so also had flocks and herds. The flags mark that he cried to Heaven against his fellow and that a court on earth was available to him. Rav Ḥanan learns from Sarai, who died first; the rule applies only when he could have gone to court. -/
namespace Talmud.DragWoodAfterTheRich
open Catalog

def paragraph2 : List String := ["א\"ל", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא", "דאמרי", "אינשי", "בתר", "מרי", "ניכסי", "ציבי", "משך", "א\"ל", "דכתיב", "(בראשית", "יג,", "ה)", "וגם", "ללוט", "ההולך", "את", "אברם", "היה", "צאן", "ובקר", "ואהלים"]
def paragraph3 : List String := ["אמר", "רב", "חנן", "המוסר", "דין", "על", "חבירו", "הוא", "נענש", "תחילה", "שנאמר", "(בראשית", "טז,", "ה)", "ותאמר", "שרי", "אל", "אברם", "חמסי", "עליך", "וכתיב", "(בראשית", "כג,", "ב)", "ויבא", "אברהם", "לספוד", "לשרה", "ולבכותה", "והני", "מילי", "דאית", "ליה", "דינא", "בארעא"]

def words : List String := paragraph2 ++ paragraph3
abbrev askedBy (questioner : Bool) : Person := if questioner then «rava» else «rabbah-b-mari»
abbrev punishedFirst (p : Person) (handsOverJudgment courtOnEarth : Bool) : Bool := decide (p = «rav-hanan») && handsOverJudgment && courtOnEarth

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((words.drop 2).take 3 = ["לרבה", "בר", "מרי"]) else
  if p = «rav-hanan» then decide ((words.drop 30).take 2 = ["רב", "חנן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     inPassage «rav-hanan» = true ∧
     (words.drop 0).take 8 = ["א\"ל", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא"]) ∧
    (askedBy true = «rava» ∧ askedBy false = «rabbah-b-mari») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     inPassage «rav-hanan» = true ∧
     (words.drop 32).take 7 = ["המוסר", "דין", "על", "חבירו", "הוא", "נענש", "תחילה"]) ∧
    (punishedFirst «rav-hanan» h c = true ↔ h = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

end Talmud.DragWoodAfterTheRich
