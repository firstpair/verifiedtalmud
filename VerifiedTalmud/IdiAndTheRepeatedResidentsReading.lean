import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 61a:2–3. True denotes reaching the far end and false the middle. Test the proposed basis for traversing the city in the two cases described. Placing the eiruv inside the other city permits traversal in either direction. This reading supplies no ruling on measuring. -/
namespace Talmud.IdiAndTheRepeatedResidentsReading
open Catalog

def paragraph2 : List String := ["מאי", "טעמא", "לאו", "משום", "דהני", "כלתה", "מדתן", "בחצי", "העיר", "והני", "כלתה", "מדתן", "בסוף", "העיר"]
def paragraph3 : List String := ["ורבי", "אידי", "אנשי", "אנשי", "תני", "ומוקים", "לה", "בנותן", "אבל", "מודד", "לא", "תנן"]

def words : List String := paragraph2 ++ paragraph3
abbrev evidence (placement endpoint : Bool) := placement || endpoint

def inPassage (p : Person) : Bool :=
  if p = «rabbi-idi-eruvin» then decide ((words.drop 14).take 2 = ["ורבי", "אידי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-idi-eruvin» = true ∧
     (words.drop 5).take 4 = ["כלתה", "מדתן", "בחצי", "העיר"] ∧
     (words.drop 10).take 4 = ["כלתה", "מדתן", "בסוף", "העיר"]) ∧
    (evidence false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-idi-eruvin» = true ∧
     (words.drop 14).take 5 = ["ורבי", "אידי", "אנשי", "אנשי", "תני"] ∧
     (words.drop 19).take 7 = ["ומוקים", "לה", "בנותן", "אבל", "מודד", "לא", "תנן"]) ∧
    (evidence true e = true ∧ evidence true e = evidence true (!e)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.IdiAndTheRepeatedResidentsReading
