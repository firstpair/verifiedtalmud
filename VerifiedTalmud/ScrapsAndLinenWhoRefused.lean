import VerifiedTalmud.Catalog
/-! 73a:6. In the first version Rabbi Yishmael son of Rabbi Yosei wanted to fix the price of linen garments in advance and Rabbi refused him. In the other version Rabbi wanted to do so with metal scraps and Rabbi Yishmael refused. In each version the one who asks is not the one who refuses. -/
namespace Talmud.ScrapsAndLinenWhoRefused
open Catalog

def words : List String := ["בעא", "מיניה", "ר'", "אסי", "מר'", "יוחנן", "מהו", "לעשות", "בגרוטאות", "כן", "א\"ל", "ביקש", "ר'", "ישמעאל", "ברבי", "יוסי", "לעשות", "כן", "בכלי", "פשתן", "ולא", "הניחו", "רבי", "איכא", "דאמרי", "ביקש", "רבי", "לעשות", "בגרוטאות", "כן", "ולא", "הניחו", "ר'", "ישמעאל", "בר'", "יוסי"]

abbrev refuser (linenVersion : Bool) : Person := if linenVersion then «rabi» else «rabbi-yishmael-b-yose»
abbrev requester (linenVersion : Bool) : Person := if linenVersion then «rabbi-yishmael-b-yose» else «rabi»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 0).take 4 = ["בעא", "מיניה", "ר'", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["מר'", "יוחנן"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 13).take 3 = ["ישמעאל", "ברבי", "יוסי"]) else
  if p = «rabi» then decide ((words.drop 20).take 3 = ["ולא", "הניחו", "רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 12 = ["ביקש", "ר'", "ישמעאל", "ברבי", "יוסי", "לעשות", "כן", "בכלי", "פשתן", "ולא", "הניחו", "רבי"]) ∧
    (refuser true = «rabi» ∧ requester true = «rabbi-yishmael-b-yose») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 23).take 9 = ["איכא", "דאמרי", "ביקש", "רבי", "לעשות", "בגרוטאות", "כן", "ולא", "הניחו"]) ∧
    (refuser false = «rabbi-yishmael-b-yose» ∧ ∀ v : Bool, refuser v ≠ requester v) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScrapsAndLinenWhoRefused
