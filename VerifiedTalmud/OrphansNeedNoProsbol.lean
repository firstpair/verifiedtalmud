import VerifiedTalmud.Catalog
/-! 37a:1–2. No; the flags mark orphans as creditors and the court standing as their father. Rabban Gamliel and his court were the fathers of orphans; ר"ג is left unnamed as an abbreviation, though the English reads Rabban Gamliel. -/
namespace Talmud.OrphansNeedNoProsbol
open Catalog

def paragraph1 : List String := ["אינן", "צריכין", "פרוזבול"]
def paragraph2 : List String := ["וכן", "תני", "רמי", "בר", "חמא", "היתומים", "אינן", "צריכין", "פרוזבול", "ר\"ג", "ובית", "דינו", "אביהן", "של", "יתומין", "היו"]

def words : List String := paragraph1 ++ paragraph2
abbrev needsProsbol (orphan courtIsFather : Bool) : Bool := !(orphan && courtIsFather)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 5).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 3 = ["אינן", "צריכין", "פרוזבול"]) ∧
    (needsProsbol true true = false ∧ needsProsbol false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 15).take 4 = ["אביהן", "של", "יתומין", "היו"]) ∧
    (needsProsbol o false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OrphansNeedNoProsbol
