import VerifiedTalmud.Catalog
/-! 43b:18. Strip connecting particles from the jewelry names and count the listed categories. Count the hot water vessel as one category and include both household fabrics. No classification outside these lists is assumed. -/
namespace Talmud.ShmuelsEightLocationsForImages
open Catalog

def words : List String := ["תניא", "כוותיה", "דשמואל", "מכובדין", "שעל", "השירין", "ועל", "הנזמים", "ועל", "הטבעות", "מבוזין", "שעל", "היורות", "ועל", "הקומקמסין", "ועל", "מחמי", "חמים", "ושעל", "הסדינין", "ועל", "המטפחות:"]

abbrev honored := ["שירין","נזמים","טבעות"]
abbrev lowly := ["יורות","קומקמסין","מחמי חמים","סדינין","מטפחות"]

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 7 = ["מכובדין", "שעל", "השירין", "ועל", "הנזמים", "ועל", "הטבעות"]) ∧
    (honored.length = 3 ∧ honored.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 12 = ["מבוזין", "שעל", "היורות", "ועל", "הקומקמסין", "ועל", "מחמי", "חמים", "ושעל", "הסדינין", "ועל", "המטפחות:"]) ∧
    ((honored ++ lowly).length = 8 ∧ (honored ++ lowly).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelsEightLocationsForImages
