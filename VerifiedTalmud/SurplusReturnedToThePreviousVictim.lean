import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36b:4–5. The first flag says the victim’s damages leave a surplus, the second that the recipient is the previous victim. Ravina reads the mishna so that the surplus goes back to the previous injured party. The first flag says he was negligent as a bailee, the second that he had seized the ox. Ravin reports Rabbi Yoḥanan: the mishna speaks of a seizing victim who became a bailee and was negligent. -/
namespace Talmud.SurplusReturnedToThePreviousVictim
open Catalog

def paragraph4 : List String := ["אמר", "רבינא", "הכי", "קתני", "אם", "יש", "בו", "מותר", "בנזקיו", "יחזיר", "לשלפניו"]
def paragraph5 : List String := ["וכן", "כי", "אתא", "רבין", "אמר", "ר'", "יוחנן", "משום", "פשיעת", "שומרין", "נגעו", "בה"]

def words : List String := paragraph4 ++ paragraph5
abbrev returnsSurplus (surplus previousVictim : Bool) : Bool := surplus && previousVictim
abbrev baileeLiable (negligent seized : Bool) : Bool := negligent && seized

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «ravin» then decide ((words.drop 14).take 1 = ["רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 7 = ["אם", "יש", "בו", "מותר", "בנזקיו", "יחזיר", "לשלפניו"]) ∧
    (returnsSurplus s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 5 = ["משום", "פשיעת", "שומרין", "נגעו", "בה"]) ∧
    (baileeLiable n true = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SurplusReturnedToThePreviousVictim
