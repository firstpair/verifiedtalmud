import VerifiedTalmud.Catalog
/-! 84b:10. The general rule invoked here already covers a human victim regardless of the source. The first flag identifies an ox as the source. Limit the challenge to the human and bovine alternatives considered. This is the objection before its resolution. -/
namespace Talmud.IdentifyingTheInjuredPartyInBabylonia
open Catalog

def words : List String := ["ושור", "בשור", "גובין", "בבבל", "והאמר", "רבא", "שור", "שהזיק", "אין", "גובין", "אותו", "בבבל", "דאזיק", "מאן", "אילימא", "דאזיק", "אדם", "מאי", "איריא", "שור", "דאזיק", "אדם", "אפילו", "אדם", "דאזיק", "אדם", "נמי", "אין", "גובין", "אותו", "בבבל", "אלא", "פשיטא", "דאזיק", "שור", "וקתני", "אין", "גובין", "אותו", "בבבל"]

abbrev generalCase (person : Bool) := person
abbrev informative (ox victimPerson : Bool) := ox && !generalCase victimPerson

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["רבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 8 = ["והאמר", "רבא", "שור", "שהזיק", "אין", "גובין", "אותו", "בבבל"] ∧
     (words.drop 14).take 6 = ["אילימא", "דאזיק", "אדם", "מאי", "איריא", "שור"] ∧
     (words.drop 22).take 9 = ["אפילו", "אדם", "דאזיק", "אדם", "נמי", "אין", "גובין", "אותו", "בבבל"]) ∧
    (informative o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 31).take 9 = ["אלא", "פשיטא", "דאזיק", "שור", "וקתני", "אין", "גובין", "אותו", "בבבל"]) ∧
    (informative true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.IdentifyingTheInjuredPartyInBabylonia
