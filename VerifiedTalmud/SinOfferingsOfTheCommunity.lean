import VerifiedTalmud.Catalog
/-! 16a:20. The mishna at 15a:3: Rabbi Shimon reasons from the offspring, the substitute and the offering whose owner died. The flag says whether it is an individual offering. Just as those apply only to an individual, so do atonement and the passing year. -/
namespace Talmud.SinOfferingsOfTheCommunity
open Catalog

def words : List String := ["אר\"ש", "מה", "מצינו", "כו'"]

def context15ap3 : List String := ["רבי", "יהודה", "אומר", "תמות", "ר\"ש", "אומר", "מה", "מצינו", "בולד", "חטאת", "ובתמורת", "חטאת", "ובחטאת", "שמתו", "בעליה", "דברים", "אמורים", "ביחיד", "ולא", "בצבור", "אף", "שכפרו", "בעליה", "ועיברה", "שנתה", "ביחיד", "דברים", "אמורים", "ולא", "בציבור"]
abbrev dies2382 (individual : Bool) : Bool := individual
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context15ap3.drop 4).take 4 = ["ר\"ש", "אומר", "מה", "מצינו"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 1 = ["אר\"ש"]) ∧
    (dies2382 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 3 = ["מה", "מצינו", "כו'"]) ∧
    (dies2382 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinOfferingsOfTheCommunity
