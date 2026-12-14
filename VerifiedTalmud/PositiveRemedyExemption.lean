import VerifiedTalmud.Catalog
/-! 62a:8. The flags record a violation and an available positive act of repair. Liability here means the penalty from which the lender and guarantor are exempted. This follows the proposed reading that the remedy is an instruction to return the interest. The passage goes on to test that reading. -/
namespace Talmud.PositiveRemedyExemption
open Catalog

def words : List String := ["תנאי", "היא", "דתניא", "רבי", "נחמיה", "ורבי", "אליעזר", "בן", "יעקב", "פוטרין", "את", "המלוה", "ואת", "הערב", "מפני", "שיש", "בהן", "קום", "עשה", "מאי", "קום", "עשה", "לאו", "משום", "דאמרינן", "להו", "קומו", "אהדורו"]

abbrev liable (violated remedy : Bool) := violated && !remedy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 4).take 1 = ["נחמיה"]) else
  if p = «rabbi-eliezer-b-yaakov-(ii)» then decide ((words.drop 6).take 3 = ["אליעזר", "בן", "יעקב"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-eliezer-b-yaakov-(ii)» = true ∧
     (words.drop 9).take 10 = ["פוטרין", "את", "המלוה", "ואת", "הערב", "מפני", "שיש", "בהן", "קום", "עשה"]) ∧
    (liable v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v r : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-eliezer-b-yaakov-(ii)» = true ∧
     (words.drop 19).take 9 = ["מאי", "קום", "עשה", "לאו", "משום", "דאמרינן", "להו", "קומו", "אהדורו"]) ∧
    (liable v r = true ↔ v = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases r <;> decide

end Talmud.PositiveRemedyExemption
