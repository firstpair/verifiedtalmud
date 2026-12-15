import VerifiedTalmud.Catalog
/-! 100a:8. He has rendered the grain forbidden and is liable. The first flag marks direct action with his own hands, the second that the vine is his. There too he acts with his own hands, while the question concerns indirect causation; without direct action there is no liability here. -/
namespace Talmud.VineDrapedOverAnothersGrain
open Catalog

def words : List String := ["אלא", "הא", "ר'", "מאיר", "דתנן", "המסכך", "גפנו", "על", "גבי", "תבואתו", "של", "חבירו", "הרי", "זה", "קידש", "וחייב", "התם", "נמי", "קא", "עביד", "בידים"]

abbrev liable (byHand ownVine : Bool) : Bool := byHand && ownVine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 4 = ["אלא", "הא", "ר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 4 = ["הרי", "זה", "קידש", "וחייב"]) ∧
    (liable true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 5 = ["התם", "נמי", "קא", "עביד", "בידים"]) ∧
    (liable false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.VineDrapedOverAnothersGrain
