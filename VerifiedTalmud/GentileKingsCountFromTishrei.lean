import VerifiedTalmud.Catalog
/-! 3a:14. Months are numbered from Nisan (1), so Tishrei is 7 and Kislev 9; the following Nisan is 13. Nehemiah dates Kislev and the next Nisan both to the twentieth year, so no new year fell between them: a Tishrei new year fits, a Nisan new year does not. From Kislev to Adar no Tishrei intervenes; from Elul to Kislev one does. -/
namespace Talmud.GentileKingsCountFromTishrei
open Catalog

def words : List String := ["א\"ר", "חסדא", "לא", "שנו", "אלא", "למלכי", "ישראל", "אבל", "למלכי", "אומות", "העולם", "מתשרי", "מנינן", "שנא'", "(נחמיה", "א,", "א)", "דברי", "נחמיה", "בן", "חכליה", "ויהי", "בחדש", "כסליו", "שנת", "עשרים", "וגו'", "וכתיב", "(נחמיה", "ב,", "א)", "ויהי", "בחדש", "ניסן", "שנת", "עשרי'", "לארתחשסתא", "וגו'"]

abbrev crosses (newYear fromMonth toMonth : Nat) : Bool := (fromMonth < newYear && newYear ≤ toMonth) || (fromMonth < newYear + 12 && newYear + 12 ≤ toMonth)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 3 = ["חסדא", "לא", "שנו"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 7).take 6 = ["אבל", "למלכי", "אומות", "העולם", "מתשרי", "מנינן"]) ∧
    (crosses 7 9 13 = false ∧ crosses 1 9 13 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 21).take 5 = ["ויהי", "בחדש", "כסליו", "שנת", "עשרים"]) ∧
    (crosses 7 9 12 = false ∧ crosses 7 6 9 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileKingsCountFromTishrei
