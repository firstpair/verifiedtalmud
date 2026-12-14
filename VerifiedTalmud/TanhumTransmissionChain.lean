import VerifiedTalmud.Catalog
/-! 16b:29. Record the first chain of attribution in the paragraph link by link. The final alternative attributes the statement to Rav Huna alone. The middle alternative, through a Rabbi Tanḥum, is not modeled. -/
namespace Talmud.TanhumTransmissionChain
open Catalog

def words : List String := ["אמר", "רבי", "תנחום", "בריה", "דרבי", "חייא", "איש", "כפר", "עכו", "אמר", "רבי", "יעקב", "בר", "אחא", "אמר", "ר'", "שמלאי", "ואמרי", "לה", "אמר", "ר'", "תנחום", "אמר", "רב", "הונא", "ואמרי", "לה", "אמר", "רב", "הונא", "לחודיה"]

abbrev source (p : Person) : Option Person := if p = «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» then some «rabbi-yaakov-b-acha» else if p = «rabbi-yaakov-b-acha» then some «rabbi-simlai» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» then decide ((words.drop 2).take 7 = ["תנחום", "בריה", "דרבי", "חייא", "איש", "כפר", "עכו"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 11).take 3 = ["יעקב", "בר", "אחא"]) else
  if p = «rabbi-simlai» then decide ((words.drop 16).take 1 = ["שמלאי"]) else
  if p = «rav-huna» then decide ((words.drop 24).take 1 = ["הונא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-simlai» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 17 = ["אמר", "רבי", "תנחום", "בריה", "דרבי", "חייא", "איש", "כפר", "עכו", "אמר", "רבי", "יעקב", "בר", "אחא", "אמר", "ר'", "שמלאי"]) ∧
    (source «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» = some «rabbi-yaakov-b-acha» ∧ source «rabbi-yaakov-b-acha» = some «rabbi-simlai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-simlai» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 25).take 6 = ["ואמרי", "לה", "אמר", "רב", "הונא", "לחודיה"]) ∧
    (source «rav-huna» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TanhumTransmissionChain
