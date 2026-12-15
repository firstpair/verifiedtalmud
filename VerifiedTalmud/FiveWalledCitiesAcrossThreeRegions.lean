import VerifiedTalmud.Catalog
/-! 32a:13. Count only the five named in the geographical gloss. Treat the single final regional label as governing all three preceding names. -/
namespace Talmud.FiveWalledCitiesAcrossThreeRegions
open Catalog

def words : List String := ["ואלו", "הן", "בתי", "ערי", "חומה", "כו':", "תנא", "גמלא", "בגליל", "וגדוד", "בעבר", "הירדן", "וחדיד", "ואונה", "וירושלים", "ביהודה", "מאי", "קאמר"]

inductive Region where | galilee | transjordan | judea deriving DecidableEq
inductive City where | gamla | gedod | hadid | ono | jerusalem deriving DecidableEq
abbrev places := [(City.gamla,Region.galilee),(.gedod,.transjordan),(.hadid,.judea),(.ono,.judea),(.jerusalem,.judea)]

theorem textualCase  :
    ((words.drop 7).take 9 = ["גמלא", "בגליל", "וגדוד", "בעבר", "הירדן", "וחדיד", "ואונה", "וירושלים", "ביהודה"]) ∧
    ((places.map Prod.fst).Nodup ∧ places.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Region) :
    ((words.drop 12).take 4 = ["וחדיד", "ואונה", "וירושלים", "ביהודה"]) ∧
    (1 < (places.map Prod.snd).count r ↔ r = .judea) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FiveWalledCitiesAcrossThreeRegions
