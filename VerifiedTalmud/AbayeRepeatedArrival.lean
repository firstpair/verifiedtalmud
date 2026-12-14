import VerifiedTalmud.Catalog
/-! 58a:8. Count the exact normalized two-word sequence in the account of Rav Tovi. Compare starting positions with the first word of the temporal phrase. -/
namespace Talmud.AbayeRepeatedArrival
open Catalog

def words : List String := ["ההוא", "אמגושא", "דהוה", "חטיט", "שכבי", "כי", "מטא", "אמערתא", "דרב", "טובי", "בר", "מתנה", "תפשיה", "בדיקניה", "אתא", "אביי", "א\"ל", "במטותא", "מינך", "שבקיה", "לשנה", "אחריתי", "הדר", "אתא", "תפשיה", "בדיקניה", "אתא", "אביי", "לא", "שבקיה", "עד", "דאייתי", "מספרא", "וגזיא", "לדיקניה"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 14).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 15).take 1 = ["אביי"]) else
  if p = «rav-tovi-b-matana» then decide ((words.drop 9).take 1 = ["טובי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-tovi-b-matana» = true ∧
     (words.drop 14).take 2 = ["אתא", "אביי"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-tovi-b-matana» = true ∧
     (words.drop 20).take 2 = ["לשנה", "אחריתי"]) ∧
    ((hits[0]?.getD 0) < 20 ∧ 20 < (hits[1]?.getD 0)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeRepeatedArrival
