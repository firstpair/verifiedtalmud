import VerifiedTalmud.Catalog
/-! 18a:1. Part for all. Torah invalidity. -/
namespace Talmud.PartOfBloodDecree
open Catalog

def words : List String := ["ור'", "יהודה", "סבר", "בהנך", "פליגי", "להניח", "דברי", "הכל", "פסול", "מאי", "טעמא", "גזירה", "מקצת", "דמו", "אטו", "כל", "דמו", "וכל", "דמו", "פסולא", "דאורייתא"]

abbrev invalid4395 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 6 = ["גזירה", "מקצת", "דמו", "אטו", "כל", "דמו"]) ∧
    (invalid4395 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["וכל", "דמו", "פסולא", "דאורייתא"]) ∧
    (invalid4395 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartOfBloodDecree
