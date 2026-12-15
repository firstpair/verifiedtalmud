import VerifiedTalmud.Catalog
/-! 35b:2–3. The first flag marks that he could renounce his property, the second the view of Beit Hillel. If he wished he could renounce his property, become poor and eat demai, so it is fit for him. The flags are as above. Rav Huna taught that Beit Shammai forbid feeding the poor demai and Beit Hillel permit it; the mishna follows Beit Hillel. -/
namespace Talmud.DemaiForTheMatza
open Catalog

def paragraph2 : List String := ["יוצא", "בדמאי", "ובמעשר", "וכו':", "דמאי", "הא", "לא", "חזי", "ליה", "כיון", "דאי", "בעי", "מפקר", "לנכסיה", "הוי", "עני", "ואוכל", "דמאי", "השתא", "נמי", "חזי", "ליה"]
def paragraph3 : List String := ["דתנן", "מאכילין", "את", "העניים", "דמאי", "ואת", "אכסניא", "דמאי", "ואמר", "רב", "הונא", "תנא", "בית", "שמאי", "אומרים", "אין", "מאכילין", "את", "העניים", "דמאי", "ואת", "האכסניא", "דמאי", "ובית", "הלל", "אומרים", "מאכילין:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayEatDemai (renouncesProperty followsHillel : Bool) : Bool := renouncesProperty && followsHillel

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 30).take 3 = ["ואמר", "רב", "הונא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 10).take 8 = ["דאי", "בעי", "מפקר", "לנכסיה", "הוי", "עני", "ואוכל", "דמאי"]) ∧
    (mayEatDemai true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 30).take 4 = ["ואמר", "רב", "הונא", "תנא"]) ∧
    (mayEatDemai r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DemaiForTheMatza
