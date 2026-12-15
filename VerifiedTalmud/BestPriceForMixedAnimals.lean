import VerifiedTalmud.Catalog
/-! 28a:7–9. They graze until blemished and are sold; with the money he brings an offering at the price of the best of them. With prices 3, 5 and 4 he brings one worth 5. First flag: the animals are sacred; second: the ruling was taught only for sacred animals. Rav Shimi bar Ashi says one mishna speaks of non-sacred and one of sacred animals: from sacred animals alone one might think non-sacred ones are nullified by a majority. Rav Kahana, who reports this, is left unnamed until the catalog splits the Rav Kahanas. -/
namespace Talmud.BestPriceForMixedAnimals
open Catalog

def paragraph7 : List String := ["ורובע", "ונרבע", "נמי", "תנינא", "נתערבו", "רובע", "ונרבע", "ירעו", "עד", "שיסתאבו", "וימכרו", "ויביא", "בדמי", "יפה", "שבהן", "מאותו", "המין"]
def paragraph8 : List String := ["אמר", "רב", "כהנא", "אמריתה", "לשמעתא", "קמיה", "דרב", "שימי", "בר", "אשי", "אמר", "לי", "חדא", "בחולין", "וחדא", "בקדשים"]
def paragraph9 : List String := ["וצריכי", "דאי", "אשמועינן", "גבי", "קדשים", "משום", "דמאיסי", "אבל", "גבי", "חולין", "אימא", "ליבטלי"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev bestPrice (prices : List Nat) : Nat := prices.foldr max 0
abbrev wouldNullify (sacred taughtOnlyForSacred : Bool) : Bool := !sacred && taughtOnlyForSacred

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 23).take 4 = ["דרב", "שימי", "בר", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 11).take 6 = ["ויביא", "בדמי", "יפה", "שבהן", "מאותו", "המין"]) ∧
    (bestPrice [3, 5, 4] = 5 ∧ bestPrice [2, 2] = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 38).take 7 = ["משום", "דמאיסי", "אבל", "גבי", "חולין", "אימא", "ליבטלי"]) ∧
    (wouldNullify false true = true ∧ wouldNullify true t = false ∧ wouldNullify false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BestPriceForMixedAnimals
