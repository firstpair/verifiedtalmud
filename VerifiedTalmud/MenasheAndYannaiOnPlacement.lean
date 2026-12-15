import VerifiedTalmud.Catalog
/-! 37a:6. The arm corresponds to the bicep and the place between the eyes to the crown. The names identify the schools. Rabbi Yannai’s school identifies the part of the crown corresponding to the soft spot on an infant’s head. -/
namespace Talmud.MenasheAndYannaiOnPlacement
open Catalog

def words : List String := ["תנא", "דבי", "מנשה", "על", "ידך", "זו", "קיבורת", "בין", "עיניך", "זו", "קדקד", "היכא", "אמרי", "דבי", "רבי", "ינאי", "מקום", "שמוחו", "של", "תינוק", "רופס"]

abbrev school (morePrecise : Bool) := if morePrecise then «rabbi-yannai» else «menasheh-(amora)»
abbrev site (arm : Bool) := if arm then "bicep" else "crown"

def inPassage (p : Person) : Bool :=
  if p = «menasheh-(amora)» then decide ((words.drop 2).take 1 = ["מנשה"]) else
  if p = «rabbi-yannai» then decide ((words.drop 14).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «menasheh-(amora)» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 3).take 8 = ["על", "ידך", "זו", "קיבורת", "בין", "עיניך", "זו", "קדקד"]) ∧
    (school false = «menasheh-(amora)» ∧ site true = "bicep" ∧ site false = "crown") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «menasheh-(amora)» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 12).take 9 = ["אמרי", "דבי", "רבי", "ינאי", "מקום", "שמוחו", "של", "תינוק", "רופס"]) ∧
    (school true = «rabbi-yannai» ∧ school true ≠ school false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MenasheAndYannaiOnPlacement
