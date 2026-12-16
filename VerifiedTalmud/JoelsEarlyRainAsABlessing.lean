import VerifiedTalmud.Catalog
/-! 6a:4. Joel addresses the children of Zion and presents the early rain as the reason for their joy. The final clause places early rain before late rain and ends with the reference to the first month. -/
namespace Talmud.JoelsEarlyRainAsABlessing
open Catalog

def words : List String := ["ויורה", "גופיה", "מנלן", "דכתיב", "(יואל", "ב,", "כג)", "ובני", "ציון", "גילו", "ושמחו", "בה'", "אלהיכם", "כי", "נתן", "לכם", "את", "המורה", "לצדקה", "ויורד", "לכם", "גשם", "מורה", "ומלקוש", "בראשון:"]

abbrev joy295 := (words.drop 7).take 4
abbrev gift295 := (words.drop 13).take 6
abbrev rains295 := words.drop 21

def inPassage (p : Person) : Bool :=
  if p = «yoel» then decide ((words.drop 4).take 1 = ["(יואל"]) else
  false

theorem textualCase  :
    (inPassage «yoel» = true ∧
     (words.drop 7).take 4 = ["ובני", "ציון", "גילו", "ושמחו"] ∧
     (words.drop 13).take 6 = ["כי", "נתן", "לכם", "את", "המורה", "לצדקה"]) ∧
    (joy295 = ["ובני","ציון","גילו","ושמחו"] ∧ gift295 = ["כי","נתן","לכם","את","המורה","לצדקה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «yoel» = true ∧
     (words.drop 19).take 6 = ["ויורד", "לכם", "גשם", "מורה", "ומלקוש", "בראשון:"]) ∧
    (rains295 = ["גשם","מורה","ומלקוש","בראשון:"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JoelsEarlyRainAsABlessing
