import VerifiedTalmud.Catalog
/-! 65b:2. Preserve the transmitted forms of cup, purse, and anger in order. Treat laughter as the single appended term of the alternative tradition. -/
namespace Talmud.TheThreeTestsAndTheAdditionalReading
open Catalog

def words : List String := ["א\"ר", "אילעאי", "בשלשה", "דברים", "אדם", "ניכר", "בכוסו", "ובכיסו", "ובכעסו", "ואמרי", "ליה", "אף", "בשחקו:"]

abbrev core := ["בכוסו", "ובכיסו", "ובכעסו"]
abbrev extended := core ++ ["בשחקו"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 1).take 1 = ["אילעאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 2).take 7 = ["בשלשה", "דברים", "אדם", "ניכר", "בכוסו", "ובכיסו", "ובכעסו"]) ∧
    (core.length = 3 ∧ core.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 9).take 4 = ["ואמרי", "ליה", "אף", "בשחקו:"]) ∧
    (extended.take 3 = core ∧ extended.length = 4 ∧ "בשחקו" ∉ core) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreeTestsAndTheAdditionalReading
