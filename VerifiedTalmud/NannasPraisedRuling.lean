import VerifiedTalmud.Catalog
/-! 176a:14. Record the direction of praise stated in the report of Rabbi Yoḥanan. The ruling is taken to follow Rabbi Yishmael, as the continuation of the passage indicates. The model records praise only. -/
namespace Talmud.NannasPraisedRuling
open Catalog

def words : List String := ["מעשה", "ובא", "לפני", "רבי", "ישמעאל", "וכו':", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "אף", "על", "פי", "שקילס", "רבי", "ישמעאל", "את", "בן", "ננס", "הלכה", "כמותו"]

abbrev praised (p : Person) : Option Person := if p = «rabbi-yishmael-b-elisha» then some «rabbi-shimon-b-nannas» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 7).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 1 = ["ישמעאל"]) else
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 21).take 2 = ["בן", "ננס"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 17).take 6 = ["שקילס", "רבי", "ישמעאל", "את", "בן", "ננס"]) ∧
    (praised «rabbi-yishmael-b-elisha» = some «rabbi-shimon-b-nannas») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 23).take 2 = ["הלכה", "כמותו"]) ∧
    (praised «rabbi-shimon-b-nannas» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NannasPraisedRuling
