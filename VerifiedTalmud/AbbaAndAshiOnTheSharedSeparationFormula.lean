import VerifiedTalmud.Catalog
/-! 150b:12. The identical four-word formula occurs twice. The introduction of Ashi’s recollection separates the two occurrences. Both reports place two words of narrative immediately after the formula. Those descriptions differ, although the formula itself coincides. -/
namespace Talmud.AbbaAndAshiOnTheSharedSeparationFormula
open Catalog

def words : List String := ["א\"ל", "ר'", "אבא", "לרב", "אשי", "במערבא", "אמרינן", "הכי", "המבדיל", "בין", "קודש", "לחול", "ועבדינן", "צורכין", "אמר", "רב", "אשי", "כי", "הוינא", "בי", "רב", "כהנא", "הוה", "אמר", "המבדיל", "בין", "קודש", "לחול", "ומסלתינן", "סילתי:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 8).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 1 = ["אבא"]) else
  if p = «rav-ashi» then decide ((words.drop 15).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 3 = ["במערבא", "אמרינן", "הכי"] ∧
     (words.drop 8).take 4 = ["המבדיל", "בין", "קודש", "לחול"] ∧
     (words.drop 17).take 5 = ["כי", "הוינא", "בי", "רב", "כהנא"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 4 < 14 ∧ 14 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 2 = ["ועבדינן", "צורכין"] ∧
     (words.drop 28).take 2 = ["ומסלתינן", "סילתי:"]) ∧
    (let a := (words.drop (hits.headD 0 + 4)).take 2; let b := words.drop (hits.getLast?.getD 0 + 4); a.length = 2 ∧ b.length = 2 ∧ a.head? ≠ b.head? ∧ a.getLast? ≠ b.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbaAndAshiOnTheSharedSeparationFormula
