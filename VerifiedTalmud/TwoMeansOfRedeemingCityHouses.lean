import VerifiedTalmud.Catalog
/-! 21a:1–2. Following the aligned reading, the negation covers both methods. Test each separately. The preceding explanation assigns the lenient view to Rabbi Shimon and the stricter one to the Rabbis. Assume ordinary full redemption with one’s own funds is available. -/
namespace Talmud.TwoMeansOfRedeemingCityHouses
open Catalog

def paragraph1 : List String := ["הא", "רבנן", "הא", "ר\"ש"]
def paragraph2 : List String := ["תני", "חדא", "לוה", "וגואל", "וגואל", "לחצאין", "ותניא", "אידך", "אין", "לוה", "וגואל", "וגואל", "לחצאין", "ל\"ק", "הא", "רבנן", "הא", "ר\"ש"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted (lenient borrowed partialPayment : Bool) := lenient || !(borrowed || partialPayment)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["לוה", "וגואל", "וגואל", "לחצאין"] ∧
     (words.drop 12).take 5 = ["אין", "לוה", "וגואל", "וגואל", "לחצאין"]) ∧
    (permitted l true false = permitted l false true ∧ permitted l true false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (b p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 5 = ["ל\"ק", "הא", "רבנן", "הא", "ר\"ש"]) ∧
    (permitted true b p = permitted false b p ↔ b = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

end Talmud.TwoMeansOfRedeemingCityHouses
