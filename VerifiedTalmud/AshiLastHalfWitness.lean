import VerifiedTalmud.Catalog
/-! 15a:11. Model a document of two equal nonempty halves indexed from zero. The witness sees a contiguous half starting at one of the two boundaries. Under the same two choices, missing the first line uniquely fixes the last observed boundary. -/
namespace Talmud.AshiLastHalfWitness
open Catalog

def words : List String := ["בפני", "נכתב", "חציו", "ובפני", "נחתם", "כולו", "פסול:", "הי", "חציו", "אלימא", "חציו", "ראשון", "והאמר", "ר\"א", "אפילו", "לא", "כתב", "בו", "אלא", "שיטה", "אחת", "לשמה", "שוב", "אינו", "צריך", "אלא", "אמר", "רב", "אשי", "חציו", "אחרון:"]

def seesFirst (start length : Nat) := start = 0 ∧ 0 < length

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 28).take 1 = ["אשי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["בפני", "נכתב", "חציו"] ∧
     (words.drop 14).take 8 = ["אפילו", "לא", "כתב", "בו", "אלא", "שיטה", "אחת", "לשמה"]) ∧
    (0 < n → seesFirst 0 n ∧ ¬ seesFirst n n) := by
  refine ⟨by decide, ?_⟩
  unfold seesFirst
  omega

theorem consequence (n s : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 25).take 6 = ["אלא", "אמר", "רב", "אשי", "חציו", "אחרון:"]) ∧
    (0 < n → (s = 0 ∨ s = n) → ¬ seesFirst s n → s + n = 2*n) := by
  refine ⟨by decide, ?_⟩
  unfold seesFirst
  omega

end Talmud.AshiLastHalfWitness
