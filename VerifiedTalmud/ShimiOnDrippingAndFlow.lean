import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10b:7. The objection preserves the fact of observation. The first coordinate records sighting and the second uninterrupted flow. Compare dripping alone with a continuous stream. They agree on sighting and differ on continuity. -/
namespace Talmud.ShimiOnDrippingAndFlow
open Catalog

def words : List String := ["אמר", "רב", "שימי", "בר", "חייא", "מדלפת", "אינה", "כרואה", "והא", "קחזיא", "אימא", "אינה", "כשופעת", "אלא", "כפוסקת"]

abbrev classification (drips flow : Bool) := (drips || flow, flow)

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-hiyya» then decide ((words.drop 1).take 4 = ["רב", "שימי", "בר", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 5).take 5 = ["מדלפת", "אינה", "כרואה", "והא", "קחזיא"]) ∧
    ((classification true false).1 = true ∧ classification true false ≠ classification false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 10).take 5 = ["אימא", "אינה", "כשופעת", "אלא", "כפוסקת"]) ∧
    ((classification true false).1 = (classification false true).1 ∧ (classification true false).2 ≠ (classification false true).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShimiOnDrippingAndFlow
