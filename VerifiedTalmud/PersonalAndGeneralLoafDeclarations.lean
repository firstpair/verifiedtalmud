import VerifiedTalmud.Catalog
/-! 22a:15. Track liability for the stated consumption and availability of redemption as separate properties in Rabbi Meir’s baraita. The speaker remains bound while the friend is outside this personal prohibition. Redemption is unavailable in the second case. -/
namespace Talmud.PersonalAndGeneralLoafDeclarations
open Catalog

def words : List String := ["למימרא", "דסברי", "רבנן", "יש", "מעילה", "בקונמות", "והתניא", "ככר", "זו", "הקדש", "ואכלה", "בין", "הוא", "בין", "חבירו", "מעל", "לפיכך", "יש", "לה", "פדיון", "ככר", "זו", "עלי", "הקדש", "(הרי)", "הוא", "מעל", "חבירו", "לא", "מעל", "לפיכך", "אין", "לה", "פדיון", "דברי", "ר\"מ"]

abbrev misuse (personal speaker : Bool) := !personal || speaker
abbrev redeem (personal : Bool) := !personal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 35).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 13 = ["ככר", "זו", "הקדש", "ואכלה", "בין", "הוא", "בין", "חבירו", "מעל", "לפיכך", "יש", "לה", "פדיון"]) ∧
    (misuse false s = true ∧ redeem false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 16 = ["ככר", "זו", "עלי", "הקדש", "(הרי)", "הוא", "מעל", "חבירו", "לא", "מעל", "לפיכך", "אין", "לה", "פדיון", "דברי", "ר\"מ"]) ∧
    ((misuse true s ≠ misuse false s ↔ s = false) ∧ redeem true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PersonalAndGeneralLoafDeclarations
