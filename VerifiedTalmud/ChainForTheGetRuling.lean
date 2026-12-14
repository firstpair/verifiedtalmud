import VerifiedTalmud.Catalog
/-! 26b:11. The second and third, Rabbi Abba bar Sheila and Rav Hamnuna the Elder, are not linked. Rav Adda bar Ahava is taken as the first of that name, who cites Rav. The ruling follows the tanna cited by abbreviation, who disqualifies it. -/
namespace Talmud.ChainForTheGetRuling
open Catalog

def words : List String := ["א\"ר", "זירא", "אמר", "ר'", "אבא", "בר", "שילא", "אמר", "רב", "המנונא", "סבא", "אמר", "רב", "אדא", "בר", "אהבה", "אמר", "רב", "הלכה", "כר\"א", "קרי", "רב", "עליה", "דר\"א", "טובינא", "דחכימי"]

def link (n : Nat) : Person := if n = 0 then «rav-zera» else if n = 3 then «rav-adda-b-ahavah-(i)» else «rav»
abbrev valid (writtenInAdvance followsRuling : Bool) := !(writtenInAdvance && followsRuling)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זירא"]) else
  if p = «rav-adda-b-ahavah-(i)» then decide ((words.drop 12).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rav» then decide ((words.drop 16).take 3 = ["אמר", "רב", "הלכה"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 3 = ["אמר", "רב", "הלכה"]) ∧
    (link 0 = «rav-zera» ∧ link 3 = «rav-adda-b-ahavah-(i)» ∧ link 4 = «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 24).take 2 = ["טובינא", "דחכימי"]) ∧
    (valid true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ChainForTheGetRuling
