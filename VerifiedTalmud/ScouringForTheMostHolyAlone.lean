import VerifiedTalmud.Catalog
/-! 96b:11–12. Rabbi Shimon: only after most holy offerings; Rabbi Yehuda: after offerings of lesser sanctity too. The flag marks most holy offerings. ר"ש in this baraita is taken as Rabbi Shimon bar Yoḥai. Since “it” was needed to exclude teruma, offerings of lesser sanctity are included. -/
namespace Talmud.ScouringForTheMostHolyAlone
open Catalog

def paragraph11 : List String := ["יכול", "שאני", "מרבה", "את", "התרומה", "ת\"ל", "אותה", "פרט", "לתרומה", "דברי", "ר'", "יהודה", "ר\"ש", "אומר", "קדשי", "קדשים", "טעונין", "מריקה", "ושטיפה", "קדשים", "קלים", "אינן", "טעונין", "מריקה", "ושטיפה", "דכתיב", "קדש", "קדשים", "קדשי", "קדשים", "אין", "קדשים", "קלים", "לא"]
def paragraph12 : List String := ["מ\"ט", "דרבי", "יהודה", "מדאיצטריך", "אותה", "למעוטי", "תרומה", "מכלל", "דקדשים", "קלים", "טעונין", "מריקה", "ושטיפה", "ור\"ש", "אמר", "לך", "אותה", "כדאמרינן"]

def words : List String := paragraph11 ++ paragraph12
abbrev scoured (p : Person) (mostHoly : Bool) : Bool := if p = «shimon-bar-yochai» then mostHoly else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 3 = ["דברי", "ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 11 = ["ר\"ש", "אומר", "קדשי", "קדשים", "טעונין", "מריקה", "ושטיפה", "קדשים", "קלים", "אינן", "טעונין"]) ∧
    (scoured «shimon-bar-yochai» true = true ∧ scoured «shimon-bar-yochai» false = false ∧ scoured «rabbi-yehudah-b-ilai» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 37).take 8 = ["מדאיצטריך", "אותה", "למעוטי", "תרומה", "מכלל", "דקדשים", "קלים", "טעונין"]) ∧
    (scoured «rabbi-yehudah-b-ilai» false = true ∧ scoured «rabbi-yehudah-b-ilai» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScouringForTheMostHolyAlone
