import VerifiedTalmud.Catalog
/-! 15b:7. Count occurrences before the corrected wording changes the referent of redemption. Locate the two original phrases before the correction to the mother’s redemption and the explanation of the decree. -/
namespace Talmud.LeviRedemptionReferent
open Catalog

def words : List String := ["אמרי", "במערבא", "משמיה", "דרבי", "חנינא", "סמוך", "לפדיונן", "מתפיסן", "לשם", "אותו", "זבח", "סמוך", "לפדיונן", "למימרא", "דבני", "פדייה", "נינהו", "אלא", "אימא", "סמוך", "לפדיון", "אמן", "מתפיסן", "לשם", "אותו", "זבח", "טעמא", "מאי", "אמר", "רבי", "לוי", "גזירה", "שמא", "יגדל", "מהן", "עדרים", "עדרים"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 5).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 30).take 1 = ["לוי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 5).take 3 = ["סמוך", "לפדיונן", "מתפיסן"] ∧
     (words.drop 11).take 3 = ["סמוך", "לפדיונן", "למימרא"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 17).take 5 = ["אלא", "אימא", "סמוך", "לפדיון", "אמן"] ∧
     (words.drop 28).take 4 = ["אמר", "רבי", "לוי", "גזירה"]) ∧
    (hits = [5, 11] ∧ 11 < 19 ∧ 19 < 28) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviRedemptionReferent
