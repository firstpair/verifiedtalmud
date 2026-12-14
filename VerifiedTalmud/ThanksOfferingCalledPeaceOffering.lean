import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4a:19–20. The first flag says the animal is a thanks offering, the second that it was slaughtered in the name of a thanks offering (otherwise of a peace offering). A thanks offering in the name of a peace offering is valid; a peace offering in the name of a thanks offering is not. Rabbi Eliezer is the Tanna Rabbi Eliezer ben Hyrcanus, whom Abba Ḥanin quotes. The flags say the slaughter deviates in type and in owner. The owner rule is drawn from the extra word “sacrifice” (zevaḥ), while “peace offering” teaches Abba Ḥanin’s ruling; deviation in owner alone is barred. -/
namespace Talmud.ThanksOfferingCalledPeaceOffering
open Catalog

def paragraph19 : List String := ["והאי", "להכי", "הוא", "דאתא", "הא", "מיבעי", "ליה", "לכדתניא", "ובשר", "זבח", "תודת", "שלמיו", "אבא", "חנין", "אומר", "משום", "רבי", "אליעזר", "בא", "ללמד", "תודה", "ששחטה", "לשם", "שלמים", "כשרה", "שלמים", "ששחטן", "לשם", "תודה", "פסולה", "מה", "הפרש", "בין", "זה", "לזה", "תודה", "קרויה", "שלמים", "ואין", "שלמים", "קרויה", "תודה"]
def paragraph20 : List String := ["אנן", "מזבח", "קאמרינן"]

def words : List String := paragraph19 ++ paragraph20
abbrev barred (kindDeviates ownerDeviates : Bool) : Bool := kindDeviates || ownerDeviates
abbrev validAsNamed (isThanks namedThanks : Bool) : Bool := isThanks || !namedThanks

def inPassage (p : Person) : Bool :=
  if p = «abba-hanan» then decide ((words.drop 12).take 2 = ["אבא", "חנין"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «abba-hanan» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 35).take 7 = ["תודה", "קרויה", "שלמים", "ואין", "שלמים", "קרויה", "תודה"]) ∧
    (validAsNamed true false = true ∧ validAsNamed false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abba-hanan» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 42).take 3 = ["אנן", "מזבח", "קאמרינן"]) ∧
    (barred false true = true ∧ barred false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThanksOfferingCalledPeaceOffering
