import VerifiedTalmud.Catalog
/-! 92b:10. The flag marks Rabbi Meir, the one who requires scraping out the nerve wherever it lies. The baraita requires scraping yet permits its fat. Rabbi Meir alone requires scraping, and still permits the fat; Rabbi Yehuda does not require scraping. -/
namespace Talmud.ScrapingAroundTheSciaticNerve
open Catalog

def words : List String := ["לא", "ס\"ד", "דתניא", "גיד", "הנשה", "מחטט", "אחריו", "בכל", "מקום", "שהוא", "ושמנו", "מותר", "מאן", "שמעת", "ליה", "דאית", "ליה", "חטיטה", "ר\"מ", "וקאמר", "שמנו", "מותר"]

abbrev scrape (meir : Bool) : Bool := meir
abbrev fitsBaraita (requiresScrape permitsFat : Bool) : Bool := requiresScrape && permitsFat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 9 = ["גיד", "הנשה", "מחטט", "אחריו", "בכל", "מקום", "שהוא", "ושמנו", "מותר"]) ∧
    (fitsBaraita (scrape true) true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 3 = ["וקאמר", "שמנו", "מותר"]) ∧
    (fitsBaraita (scrape false) true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScrapingAroundTheSciaticNerve
