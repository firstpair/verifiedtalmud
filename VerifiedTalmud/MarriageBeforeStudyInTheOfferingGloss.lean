import VerifiedTalmud.Catalog
/-! 110a:7. Use ordered event indices for the two actions described in the interpretation of a pure meal offering. Vary the second index by an arbitrary nonnegative delay. This checks only the temporal reading of afterward. -/
namespace Talmud.MarriageBeforeStudyInTheOfferingGloss
open Catalog

def words : List String := ["ומנחה", "טהורה", "זה", "הלומד", "תורה", "בטהרה", "נושא", "אשה", "ואחר", "כך", "לומד", "תורה"]

abbrev inOrder (marriage study : Nat) := marriage < study

theorem textualCase (m d : Nat) :
    ((words.drop 0).take 6 = ["ומנחה", "טהורה", "זה", "הלומד", "תורה", "בטהרה"]) ∧
    (inOrder m (m+d) ↔ 0 < d) := by
  refine ⟨by decide, ?_⟩
  unfold inOrder
  omega

theorem consequence (m s d : Nat) :
    ((words.drop 6).take 6 = ["נושא", "אשה", "ואחר", "כך", "לומד", "תורה"]) ∧
    (inOrder m s → inOrder m (s+d) ∧ ¬ inOrder (s+d) m) := by
  refine ⟨by decide, ?_⟩
  unfold inOrder
  omega

end Talmud.MarriageBeforeStudyInTheOfferingGloss
