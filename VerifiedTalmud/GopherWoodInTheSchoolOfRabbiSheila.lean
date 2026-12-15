import VerifiedTalmud.Catalog
/-! 108b:8. Rav Adda reports that the school of Rabbi Sheila (ר' שילא, rabbi-sheila) says it is mavliga; some say it is gulamish. Rav Adda is left unnamed: the plain name is ambiguous. The flag marks the alternative report. Others report it as gulamish, a willow. -/
namespace Talmud.GopherWoodInTheSchoolOfRabbiSheila
open Catalog

def words : List String := ["(בראשית", "ו,", "יד)", "עשה", "לך", "תיבת", "עצי", "גופר", "מאי", "גופר", "אמר", "רב", "אדא", "אמרי", "דבי", "ר'", "שילא", "זו", "מבליגה", "ואמרי", "לה", "גולמיש"]

abbrev wood (p : Person) (other : Bool) : String := if p = «rabbi-sheila» then (if other then "gulamish" else "mavliga") else "gopher"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-sheila» then decide ((words.drop 16).take 1 = ["שילא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-sheila» = true ∧
     (words.drop 3).take 7 = ["עשה", "לך", "תיבת", "עצי", "גופר", "מאי", "גופר"]) ∧
    (wood «rabbi-sheila» false = "mavliga") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-sheila» = true ∧
     (words.drop 17).take 5 = ["זו", "מבליגה", "ואמרי", "לה", "גולמיש"]) ∧
    (wood «rabbi-sheila» true = "gulamish" ∧ wood «rabbi-sheila» false ≠ wood «rabbi-sheila» true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GopherWoodInTheSchoolOfRabbiSheila
