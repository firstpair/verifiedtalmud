import VerifiedTalmud.Catalog
/-! 73a:9. The first flag marks lodging apart and the second eating at the master’s table. Rav relied on Rabbi Ḥiyya’s table, and Rabbi Ḥiyya on Rabbi’s. -/
namespace Talmud.RelyingOnTheMastersTable
open Catalog

def words : List String := ["ת\"ש", "דרב", "בי", "רבי", "חייא", "אמר", "אין", "אנו", "צריכין", "לערב", "שהרי", "אנו", "סומכין", "על", "שולחנו", "של", "רבי", "חייא", "ורבי", "חייא", "בי", "רבי", "אמר", "אין", "אנו", "צריכין", "לערב", "שהרי", "אנו", "סומכין", "על", "שולחנו", "של", "רבי"]

abbrev needsEruv (separateLodging eatsAtHostsTable : Bool) := separateLodging && !eatsAtHostsTable
def host (guest : Person) : Person := if guest = «rav» then «rabbi-chiyya» else «rabi»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 3 = ["דרב", "בי", "רבי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 18).take 4 = ["ורבי", "חייא", "בי", "רבי"]) else
  if p = «rabi» then decide ((words.drop 20).take 3 = ["בי", "רבי", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 12 = ["אין", "אנו", "צריכין", "לערב", "שהרי", "אנו", "סומכין", "על", "שולחנו", "של", "רבי", "חייא"]) ∧
    (needsEruv s true = false ∧ needsEruv s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 18).take 5 = ["ורבי", "חייא", "בי", "רבי", "אמר"]) ∧
    (host «rav» = «rabbi-chiyya» ∧ host «rabbi-chiyya» = «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RelyingOnTheMastersTable
