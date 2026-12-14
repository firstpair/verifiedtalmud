import VerifiedTalmud.Catalog
/-! 69a:5–6. The first flag marks a wage of the calf’s head, the second a fattener who keeps an animal of his own. Either one removes the problem of interest. As the saying goes, one who kneads feed for his ox kneads it for oxen: his own animal makes the extra work negligible, so no further wage is needed. Without either condition the arrangement needs a wage. -/
namespace Talmud.SurplusThirdAndTheCalfsHead
open Catalog

def paragraph5 : List String := ["וסבר", "רב", "אין", "קוצצין", "לו", "דינר", "והאמר", "רב", "ריש", "עגלא", "לפטומא", "מאי", "לאו", "דאמר", "ליה", "מותר", "שליש", "בשכרך"]
def paragraph6 : List String := ["לא", "דקאמר", "ליה", "אי", "מותר", "שליש", "אי", "ריש", "עגלא", "לפטומא", "איבעית", "אימא", "כי", "קאמר", "רב", "מותר", "שליש", "בשכרך", "מותר", "כגון", "דאית", "ליה", "בהמה", "לדידיה", "דאמרי", "אינשי", "גביל", "לתורא", "גביל", "לתורי"]

def words : List String := paragraph5 ++ paragraph6
abbrev wageSufficient (headOfCalf ownAnimal : Bool) : Bool := headOfCalf || ownAnimal

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["וסבר", "רב", "אין"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 8).take 3 = ["ריש", "עגלא", "לפטומא"]) ∧
    (wageSufficient true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 44).take 4 = ["גביל", "לתורא", "גביל", "לתורי"]) ∧
    (wageSufficient false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SurplusThirdAndTheCalfsHead
