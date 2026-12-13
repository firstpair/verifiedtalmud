import VerifiedTalmud.Catalog
/-! 56b:20. Rav Aḥa bar Yaakov’s suggestion cannot be satisfied by district coverage alone. The narrower requirement differs precisely when districts are covered and towns are not. On the cited parallel, restricting the two-level obligation to Israel would change the compliance judgment only for a non-Israelite jurisdiction missing at least one level. -/
namespace Talmud.CourtsInDistrictsAndTowns
open Catalog

def words : List String := ["אלא", "אמר", "רב", "אחא", "בר", "יעקב", "לא", "נצרכה", "אלא", "להושיב", "בית", "דין", "בכל", "פלך", "ופלך", "ובכל", "עיר", "ועיר", "והא", "בני", "נח", "לא", "איפקוד", "והתניא", "כשם", "שנצטוו", "ישראל", "להושיב", "בתי", "דינין", "בכל", "פלך", "ופלך", "ובכל", "עיר", "ועיר", "כך", "נצטוו", "בני", "נח", "להושיב", "בתי", "דינין", "בכל", "פלך", "ופלך", "ובכל", "עיר", "ועיר"]

def duty (district town : Bool) := district && town

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 2).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (d t : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 6).take 12 = ["לא", "נצרכה", "אלא", "להושיב", "בית", "דין", "בכל", "פלך", "ופלך", "ובכל", "עיר", "ועיר"]) ∧
    (duty d t ≠ d ↔ d = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

theorem consequence (i d t : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 24).take 12 = ["כשם", "שנצטוו", "ישראל", "להושיב", "בתי", "דינין", "בכל", "פלך", "ופלך", "ובכל", "עיר", "ועיר"] ∧
     (words.drop 36).take 13 = ["כך", "נצטוו", "בני", "נח", "להושיב", "בתי", "דינין", "בכל", "פלך", "ופלך", "ובכל", "עיר", "ועיר"]) ∧
    ((i && !duty d t) ≠ (!duty d t) ↔ i = false ∧ (d = false ∨ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> cases t <;> decide

end Talmud.CourtsInDistrictsAndTowns
