import VerifiedTalmud.Catalog
/-! 21a:10. The prohibition on passing through precedes the direction to turn aside. The path changes before movement resumes. The intervening turn separates passing through from passing onward. -/
namespace Talmud.OshayasReadingOfTheDetour
open Catalog

def words : List String := ["ר'", "אושעיא", "אמר", "מהכא", "(משלי", "ד,", "טו)", "פרעהו", "אל", "תעבר", "בו", "שטה", "מעליו", "ועבור"]

abbrev sequence67 := words.drop (words.idxOf "אל")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 1).take 1 = ["אושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 1).take 3 = ["אושעיא", "אמר", "מהכא"] ∧
     (words.drop 7).take 4 = ["פרעהו", "אל", "תעבר", "בו"]) ∧
    (sequence67.take 3 = ["אל","תעבר","בו"] ∧ sequence67[3]? = some "שטה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 11).take 3 = ["שטה", "מעליו", "ועבור"]) ∧
    (sequence67.drop 3 = ["שטה","מעליו","ועבור"] ∧ words.idxOf "תעבר" < words.idxOf "שטה" ∧ words.idxOf "שטה" < words.idxOf "ועבור") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OshayasReadingOfTheDetour
