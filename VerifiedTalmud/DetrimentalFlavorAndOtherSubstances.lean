import VerifiedTalmud.Catalog
/-! 67b:1–2. The first flag marks a mixture where only the taste is present, the second a taste that worsened it. Taste alone forbids, but a taste to the detriment permits. The first flag marks a forbidden taste that worsens the food, the second other substances that also spoil it. The halakha follows Reish Lakish’s second version: the mixture is permitted even then. -/
namespace Talmud.DetrimentalFlavorAndOtherSubstances
open Catalog

def paragraph1 : List String := ["טעמו", "ולא", "ממשו", "אסור", "ואין", "לוקין", "עליו", "ואם", "ריבה", "טעם", "לפגם", "מותר"]
def paragraph2 : List String := ["ולימא", "אם", "נתן", "טעם", "לפגם", "מותר", "הא", "קמשמע", "לן", "דאע\"ג", "דאיכא", "מילי", "אחרנייתא", "דפגמה", "בהדיה", "והלכתא", "כלישנא", "בתרא", "דריש", "לקיש"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbiddenMix (tasteOnly detrimental : Bool) : Bool := tasteOnly && !detrimental
abbrev permittedWithOthers (detrimental othersDetract : Bool) : Bool := detrimental || !othersDetract

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 30).take 2 = ["דריש", "לקיש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 5 = ["ואם", "ריבה", "טעם", "לפגם", "מותר"]) ∧
    (forbiddenMix true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 27).take 5 = ["והלכתא", "כלישנא", "בתרא", "דריש", "לקיש"]) ∧
    (permittedWithOthers true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DetrimentalFlavorAndOtherSubstances
