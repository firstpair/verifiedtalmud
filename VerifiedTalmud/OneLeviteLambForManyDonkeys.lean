import VerifiedTalmud.Catalog
/-! 4b:6–7. The flags mark that Scripture counted a surplus among the people and that it counted a surplus among the animals. It did the first and not the second, so the lambs needed no surplus count. Rabbi Ḥanina is taken to be Rabbi Ḥanina bar Ḥama. The flags mark that the children of Reuben had much cattle and that the children of Gad did too, as the verse says of both tribes. -/
namespace Talmud.OneLeviteLambForManyDonkeys
open Catalog

def paragraph6 : List String := ["אמר", "ר'", "חנינא", "שה", "אחד", "של", "בן", "לוי", "פטר", "כמה", "פטרי", "חמורים", "מישראל", "אמר", "אביי", "תדע", "שהרי", "מנה", "הכתוב", "עודפים", "באדם", "ולא", "מנה", "עודפין", "בבהמה"]
def paragraph7 : List String := ["ממאי", "דילמא", "לא", "הוי", "נפישי", "להו", "בהמות", "טובא", "לא", "ס\"ד", "דכתיב", "(במדבר", "לב,", "א)", "ומקנה", "רב", "היה", "לבני", "ראובן", "ולבני", "גד"]

def words : List String := paragraph6 ++ paragraph7
abbrev excessListed (inHumans inAnimals : Bool) : Bool := inHumans && !inAnimals
abbrev manyCattle (reuben gad : Bool) : Bool := reuben && gad

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 2).take 1 = ["חנינא"]) else
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false

theorem textualCase (h a : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 5 = ["שהרי", "מנה", "הכתוב", "עודפים", "באדם"]) ∧
    (excessListed h a = true ↔ h = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem consequence (r g : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 39).take 7 = ["ומקנה", "רב", "היה", "לבני", "ראובן", "ולבני", "גד"]) ∧
    (manyCattle r g = true ↔ r = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

end Talmud.OneLeviteLambForManyDonkeys
