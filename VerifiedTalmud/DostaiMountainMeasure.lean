import VerifiedTalmud.Catalog
/-! 58a:2. Record the attribution stated in this paragraph. Rabbi Meir is the last link named for measuring through hills. -/
namespace Talmud.DostaiMountainMeasure
open Catalog

def words : List String := ["אם", "אינו", "יכול", "להבליעו", "בזו", "אמר", "רבי", "דוסתאי", "בר", "ינאי", "משום", "ר'", "מאיר", "שמעתי", "שמקדרין", "בהרים:"]

abbrev source (p : Person) : Option Person := if p = «rabbi-dostai-b-r-yannai» then some «rabbi-meir» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dostai-b-r-yannai» then decide ((words.drop 7).take 3 = ["דוסתאי", "בר", "ינאי"]) else
  if p = «rabbi-meir» then decide ((words.drop 12).take 1 = ["מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-dostai-b-r-yannai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 4 = ["דוסתאי", "בר", "ינאי", "משום"]) ∧
    (source «rabbi-dostai-b-r-yannai» = some «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-dostai-b-r-yannai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 13).take 3 = ["שמעתי", "שמקדרין", "בהרים:"]) ∧
    (source «rabbi-meir» = none ∧ source «rabbi-dostai-b-r-yannai» ≠ source «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DostaiMountainMeasure
