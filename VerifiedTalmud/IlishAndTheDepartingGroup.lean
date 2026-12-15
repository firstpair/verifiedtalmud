import VerifiedTalmud.Catalog
/-! 65b:8. The baraita describes placing the offering in its hide and carrying it behind the shoulder. The following gloss compares this to a manner of carrying. The final single word after the attribution is the comparison to merchants in the aligned translation. -/
namespace Talmud.IlishAndTheDepartingGroup
open Catalog

def words : List String := ["יצתה", "כת", "ראשונה", "וכו':", "תנא", "כל", "אחד", "ואחד", "נותן", "פסחו", "בעורו", "ומפשיל", "לאחוריו", "אמר", "רב", "עיליש", "טייעות:"]

abbrev speaker := «rav-ilish»
abbrev report := words.drop 8
abbrev gloss := words.reverse.take 4

def inPassage (p : Person) : Bool :=
  if p = «rav-ilish» then decide ((words.drop 14).take 2 = ["רב", "עיליש"]) else
  false

theorem textualCase  :
    (inPassage «rav-ilish» = true ∧
     (words.drop 4).take 9 = ["תנא", "כל", "אחד", "ואחד", "נותן", "פסחו", "בעורו", "ומפשיל", "לאחוריו"]) ∧
    (report.take 5 = ["נותן","פסחו","בעורו","ומפשיל","לאחוריו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ilish» = true ∧
     (words.drop 13).take 4 = ["אמר", "רב", "עיליש", "טייעות:"]) ∧
    (speaker = «rav-ilish» ∧ gloss = ["טייעות:","עיליש","רב","אמר"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IlishAndTheDepartingGroup
