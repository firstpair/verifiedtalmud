import VerifiedTalmud.Catalog
/-! 29a:18–19. The first flag says he gave her an animal, the second that he had intercourse with her. With only one of the two, her payment is permitted for the altar. It speaks of payment given and intercourse only later, or intercourse and payment only later. The third flag says the two happened together; without it the payment is permitted. Rabbi Elazar then answers the question of retroactive status; his answer is beyond the cited words. -/
namespace Talmud.FeeGivenBeforeOrAfter
open Catalog

def paragraph18 : List String := ["ת\"ר", "נתן", "לה", "ולא", "בא", "עליה", "בא", "עליה", "ולא", "נתן", "לה", "אתננה", "מותר", "נתן", "לה", "ולא", "בא", "עליה", "אתננה", "קרית", "ליה", "ותו", "בא", "עליה", "ולא", "נתן", "לה", "מאי", "יהיב", "לה"]
def paragraph19 : List String := ["אלא", "הכי", "קתני", "נתן", "לה", "ואח\"כ", "בא", "עליה", "בא", "עליה", "ואח\"כ", "נתן", "לה", "אתננה", "מותר", "וליחול", "עליה", "אתנן", "למפרע", "אמר", "רבי", "אלעזר"]

def words : List String := paragraph18 ++ paragraph19
abbrev prostitutesFee (gave cameUpon : Bool) : Bool := gave && cameUpon
abbrev feeAtOnce (gave cameUpon together : Bool) : Bool := gave && cameUpon && together

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 49).take 3 = ["אמר", "רבי", "אלעזר"]) else
  false

theorem textualCase (g c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 1).take 12 = ["נתן", "לה", "ולא", "בא", "עליה", "בא", "עליה", "ולא", "נתן", "לה", "אתננה", "מותר"]) ∧
    (prostitutesFee g false = false ∧ prostitutesFee false c = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

theorem consequence (g c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 33).take 12 = ["נתן", "לה", "ואח\"כ", "בא", "עליה", "בא", "עליה", "ואח\"כ", "נתן", "לה", "אתננה", "מותר"]) ∧
    (feeAtOnce g c false = false ∧ feeAtOnce true true true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

end Talmud.FeeGivenBeforeOrAfter
