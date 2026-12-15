import VerifiedTalmud.Catalog
/-! 15a:1. The first flag marks Rabbi Yehuda’s view, the second an impure part normally eaten. For the Rabbis the frontplate effects acceptance even for eaten parts. For Rabbi Yehuda it does not effect acceptance for parts that are eaten. -/
namespace Talmud.FrontplateAndEatenParts
open Catalog

def words : List String := ["רבנן", "סברי", "הציץ", "מרצה", "על", "אכילות", "ורבי", "יהודה", "סבר", "אין", "הציץ", "מרצה", "על", "אכילות"]

abbrev frontplateAccepts (yehudaView eatenPart : Bool) : Bool := !(yehudaView && eatenPart)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["רבנן", "סברי", "הציץ", "מרצה", "על", "אכילות"]) ∧
    (frontplateAccepts false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 8 = ["ורבי", "יהודה", "סבר", "אין", "הציץ", "מרצה", "על", "אכילות"]) ∧
    (frontplateAccepts true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FrontplateAndEatenParts
