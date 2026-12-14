import VerifiedTalmud.Catalog
/-! 8a:15. The report first introduces a parallel teaching and then gives its content. Check the words after both occurrences. Compare the position of the seasonal term with the repeated name and the attribution to Rabbi Eliezer. -/
namespace Talmud.HisdaSeasonReport
open Catalog

def words : List String := ["ואיבעית", "אימא", "רב", "חסדא", "כרבי", "זירא", "מתני", "לה", "דרבי", "זירא", "אמר", "לתקופה", "ור\"א", "היא", "דאמר", "בתשרי", "נברא", "העולם"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 5).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 1 = ["חסדא"]) else
  if p = «rav-zera» then decide ((words.drop 5).take 1 = ["זירא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 1 = ["ור\"א"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 6 = ["רב", "חסדא", "כרבי", "זירא", "מתני", "לה"] ∧
     (words.drop 8).take 4 = ["דרבי", "זירא", "אמר", "לתקופה"]) ∧
    (hits.map (fun i => letters (words.getD (i+1) "")) = ["מתני","אמר"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 7 = ["לתקופה", "ור\"א", "היא", "דאמר", "בתשרי", "נברא", "העולם"]) ∧
    (hits.reverse.headD 0 < 11 ∧ 11 < 12 ∧ 12 < 15) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisdaSeasonReport
