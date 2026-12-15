import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 39a:10–11. Terms: 0 “from the corner”, 1 “from the base”. Ravina reads “from the corner” literally and “from the base” as blood fit for the base. The flag says both phrases mean “fit for”. Then “fit for the corner” would make “fit for the base” redundant. Rav Taḥlifa bar Gazza is taken to be the catalog’s Rav Taḥlifa bar Giza. -/
namespace Talmud.FromTheCornerAndFromTheBase
open Catalog

def paragraph10 : List String := ["רבינא", "אמר", "מן", "הקרן", "ממש", "מן", "היסוד", "מן", "הראוי", "ליסוד"]
def paragraph11 : List String := ["אמר", "ליה", "רב", "תחליפא", "בר", "גזא", "לרבינא", "אימא", "אידי", "ואידי", "ראוי", "הוא", "האי", "מאי", "השתא", "ראוי", "לקרן", "אמרת", "לא", "ראוי", "ליסוד", "מיבעיא", "אלא", "מן", "הקרן", "מן", "הקרן", "ממש", "מן", "היסוד", "מן", "הראוי", "ליסוד:"]

def words : List String := paragraph10 ++ paragraph11
abbrev literal (term : Nat) : Bool := term == 0
abbrev redundant (bothFit : Bool) : Bool := bothFit
abbrev objector (p : Person) : Bool := decide (p = «rav-tahlifa-b-giza»)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 16).take 1 = ["לרבינא"]) else
  if p = «rav-tahlifa-b-giza» then decide ((words.drop 12).take 4 = ["רב", "תחליפא", "בר", "גזא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-tahlifa-b-giza» = true ∧
     (words.drop 0).take 10 = ["רבינא", "אמר", "מן", "הקרן", "ממש", "מן", "היסוד", "מן", "הראוי", "ליסוד"]) ∧
    (literal 0 = true ∧ literal 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-tahlifa-b-giza» = true ∧
     (words.drop 24).take 8 = ["השתא", "ראוי", "לקרן", "אמרת", "לא", "ראוי", "ליסוד", "מיבעיא"]) ∧
    (redundant b = b ∧ redundant true = true ∧ objector «rav-tahlifa-b-giza» = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FromTheCornerAndFromTheBase
