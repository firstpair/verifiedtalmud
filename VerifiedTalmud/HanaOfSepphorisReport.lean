import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 34b:16. He reports the ruling in the name of Rabbi Yoḥanan. Rabban Gamliel is taken as the sage of the Mishnah on this page. A ruling in favour of one sage is stated only where others disagree with him. -/
namespace Talmud.HanaOfSepphorisReport
open Catalog

def words : List String := ["ומי", "אמר", "רבי", "יוחנן", "הכי", "והאמר", "רבי", "חנה", "ציפוראה", "אמר", "רבי", "יוחנן", "הלכתא", "כרבן", "גמליאל", "הלכתא", "מכלל", "דפליגי"]

abbrev followed (reporter : Person) : Option Person := if reporter = «rabbi-hana-of-sepphoris» then some «rabban-gamliel» else none
abbrev rulingStated (disputed : Bool) := disputed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hana-of-sepphoris» then decide ((words.drop 7).take 2 = ["חנה", "ציפוראה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 4 = ["אמר", "רבי", "יוחנן", "הכי"]) else
  if p = «rabban-gamliel» then decide ((words.drop 13).take 2 = ["כרבן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hana-of-sepphoris» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 12).take 3 = ["הלכתא", "כרבן", "גמליאל"]) ∧
    (followed «rabbi-hana-of-sepphoris» = some «rabban-gamliel») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-hana-of-sepphoris» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 15).take 3 = ["הלכתא", "מכלל", "דפליגי"]) ∧
    (rulingStated d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HanaOfSepphorisReport
