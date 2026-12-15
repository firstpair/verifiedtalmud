import VerifiedTalmud.Catalog
/-! 73b:5. Model only the reported counterfactual conditional on the overturning. Separate the one-way conditional from the outcome of the narrated journey. Both values are compatible when the antecedent fails. -/
namespace Talmud.TheNearbyShipInRabbasFishAccount
open Catalog

def words : List String := ["ואמר", "רבה", "בר", "בר", "חנה", "זימנא", "חדא", "הוה", "קא", "אזלינן", "בספינתא", "וחזינן", "ההוא", "כוורא", "דיתבא", "ליה", "חלתא", "אגביה", "וקדח", "אגמא", "עילויה", "סברינן", "יבשתא", "היא", "וסלקינן", "ואפינן", "ובשלינן", "אגביה", "וכד", "חם", "גביה", "אתהפיך", "ואי", "לאו", "דהוה", "מקרבא", "ספינתא", "הוה", "טבעינן"]

abbrev consistent (turns close drown : Bool) := !(turns && !close) || drown

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 28).take 4 = ["וכד", "חם", "גביה", "אתהפיך"] ∧
     (words.drop 32).take 7 = ["ואי", "לאו", "דהוה", "מקרבא", "ספינתא", "הוה", "טבעינן"]) ∧
    (consistent true false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 32).take 7 = ["ואי", "לאו", "דהוה", "מקרבא", "ספינתא", "הוה", "טבעינן"]) ∧
    (consistent true true true = true ∧ consistent true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheNearbyShipInRabbasFishAccount
