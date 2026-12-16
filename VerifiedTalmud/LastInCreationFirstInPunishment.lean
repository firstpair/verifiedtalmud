import VerifiedTalmud.Catalog
/-! 61a:8. Index the stages from zero. Behind means the final stage in this reading of the psalm. Use the first index for punishment. For any nontrivial creation order this is earlier than the final index. -/
namespace Talmud.LastInCreationFirstInPunishment
open Catalog

def words : List String := ["בשלמא", "למאן", "דאמר", "פרצוף", "היינו", "דכתיב", "אחור", "וקדם", "צרתני", "אלא", "למאן", "דאמר", "זנב", "מאי", "אחור", "וקדם", "צרתני", "כדרבי", "אמי", "דאמר", "ר'", "אמי", "אחור", "למעשה", "בראשית", "וקדם", "לפורענות"]

abbrev position141 (last : Nat) (punishment : Bool) := if punishment then 0 else last

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 17).take 2 = ["כדרבי", "אמי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 22).take 3 = ["אחור", "למעשה", "בראשית"]) ∧
    (position141 n false = n) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 25).take 2 = ["וקדם", "לפורענות"]) ∧
    (0 < n → position141 n true < position141 n false) := by
  refine ⟨by decide, ?_⟩
  simp [position141]

end Talmud.LastInCreationFirstInPunishment
