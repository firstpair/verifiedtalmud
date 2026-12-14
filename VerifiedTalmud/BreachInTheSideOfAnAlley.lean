import VerifiedTalmud.Catalog
/-! 6a:7–10. The first flag says the side breach is at least four handbreadths wide, the second that many people cross through it. On Rav Huna’s reading the breach alone prohibits carrying; Rav Ḥanan bar Rava says the crossing public is what decides there. The first flag says remnants of a wall remain at the breach, the second that many people cross. Remnants make passage hard, so the breach does not cancel the partitions. Rabbi Ami and Rav Asi are left unnamed here because the pair is written with mixed titles. -/
namespace Talmud.BreachInTheSideOfAnAlley
open Catalog

def paragraph7 : List String := ["אלא", "לאו", "בעשר", "וקאמר", "רב", "תורתו", "כמפולש", "אלמא", "פירצת", "מבוי", "מצידו", "בד'"]
def paragraph8 : List String := ["ורב", "חנן", "בר", "רבא", "שאני", "התם", "דקא", "בקעי", "בה", "רבים"]
def paragraph9 : List String := ["מכלל", "דרב", "הונא", "סבר", "אע\"ג", "דלא", "בקעי", "בה", "רבים", "מ\"ש", "מדר'", "אמי", "ורב", "אסי"]
def paragraph10 : List String := ["התם", "דאיכא", "גידודי", "הכא", "דליכא", "גידודי:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev sideBreachForbids (breachWide publicCrosses : Bool) := breachWide || publicCrosses
abbrev wallRemnantsSave (remnants publicCrosses : Bool) := remnants && !publicCrosses

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 3 = ["וקאמר", "רב", "תורתו"]) else
  if p = «rav-hanan-b-rabbah» then decide ((words.drop 12).take 4 = ["ורב", "חנן", "בר", "רבא"]) else
  if p = «rav-huna» then decide ((words.drop 22).take 4 = ["מכלל", "דרב", "הונא", "סבר"]) else
  false

theorem textualCase (w p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hanan-b-rabbah» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 7).take 5 = ["אלמא", "פירצת", "מבוי", "מצידו", "בד'"]) ∧
    (sideBreachForbids w p = false ↔ w = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

theorem consequence (r p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hanan-b-rabbah» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 36).take 5 = ["התם", "דאיכא", "גידודי", "הכא", "דליכא"]) ∧
    (wallRemnantsSave r p = true ↔ r = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

end Talmud.BreachInTheSideOfAnAlley
