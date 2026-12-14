import VerifiedTalmud.Catalog
/-! 31a:11. Quantities are counted in half olive-bulks. The first count is a separate intention to eat beyond its time; the second is the half of a mixed olive-bulk that is beyond its time. The halves do not join. A half olive-bulk does not stand in for an olive-bulk. -/
namespace Talmud.HalfOliveBulkOfPiggul
open Catalog

def words : List String := ["רב", "אשי", "מתני", "הכי", "חצי", "זית", "חוץ", "לזמנו", "וכזית", "חציו", "חוץ", "למקומו", "וחציו", "חוץ", "לזמנו", "תני", "בר", "קפרא", "פיגול", "אין", "חצי", "זית", "מועיל", "במקום", "כזית"]

abbrev piggul (timeHalves mixedTimeHalves : Nat) : Bool := 2 ≤ timeHalves || 2 ≤ mixedTimeHalves

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 1 = ["אשי"]) else
  if p = «bar-kappara» then decide ((words.drop 17).take 1 = ["קפרא"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 4).take 11 = ["חצי", "זית", "חוץ", "לזמנו", "וכזית", "חציו", "חוץ", "למקומו", "וחציו", "חוץ", "לזמנו"]) ∧
    (piggul 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 18).take 7 = ["פיגול", "אין", "חצי", "זית", "מועיל", "במקום", "כזית"]) ∧
    (piggul 2 0 = true ∧ piggul 1 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfOliveBulkOfPiggul
