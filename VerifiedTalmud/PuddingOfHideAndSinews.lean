import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77b:4–5. Rabba bar Rav Ḥana says the derivation is needed only where the parts were cooked into a meat pudding: even then they are not edible flesh and impart no impurity of a carcass. The flags mark edible flesh and preparation as a pudding. The flags mark that the hide is cooked and that it is repulsive. A cooked hide counts as food for the impurity of foods, but a donkey hide may be too repulsive to count even when cooked. -/
namespace Talmud.PuddingOfHideAndSinews
open Catalog

def paragraph4 : List String := ["ואמר", "רבה", "בר", "רב", "חנא", "לא", "נצרכה", "אלא", "שעשאן", "ציקי", "קדרה"]
def paragraph5 : List String := ["לעולם", "טומאת", "אוכלין", "ושאני", "עור", "חמור", "דמאיס:"]

def words : List String := paragraph4 ++ paragraph5
abbrev carcassImpurity (edibleFlesh pudding : Bool) : Bool := edibleFlesh && (pudding || !pudding)
abbrev foodImpurity (cooked repulsive : Bool) : Bool := cooked && !repulsive
abbrev expounder : Person := «rabba-b-rav-hana»

def inPassage (p : Person) : Bool :=
  if p = «rabba-b-rav-hana» then decide ((words.drop 1).take 4 = ["רבה", "בר", "רב", "חנא"]) else
  false

theorem textualCase  :
    (inPassage «rabba-b-rav-hana» = true ∧
     (words.drop 5).take 6 = ["לא", "נצרכה", "אלא", "שעשאן", "ציקי", "קדרה"]) ∧
    (expounder = «rabba-b-rav-hana» ∧ carcassImpurity false true = false ∧ carcassImpurity true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabba-b-rav-hana» = true ∧
     (words.drop 14).take 4 = ["ושאני", "עור", "חמור", "דמאיס:"]) ∧
    (foodImpurity true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PuddingOfHideAndSinews
