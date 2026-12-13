import VerifiedTalmud.Catalog
/-! 9a:12. Under Rabbi Shimon’s comparison only the anointed priest changes position between a provisional and a definite guilt offering. The two roles whose outcomes match the individual in both cases are the individual and the leader. The court never joins them, and the priest joins only in one case. -/
namespace Talmud.ShimonOnTwoGuiltOfferings
open Catalog

def words : List String := ["גמ׳", "תניא", "ר\"ש", "היה", "נותן", "כלל", "כל", "שהיחיד", "באשם", "תלוי", "הנשיא", "כיוצא", "בו", "משיח", "וב\"ד", "פטורין", "וכל", "שהוא", "באשם", "ודאי", "נשיא", "ומשיח", "כיוצא", "בהן", "וב\"ד", "פטורין"]

inductive Role where | individual | leader | anointed | court deriving DecidableEq
def owes (certain : Bool) : Role → Bool
  | .individual | .leader => true
  | .anointed => certain
  | .court => false

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (r : Role) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 10 = ["כל", "שהיחיד", "באשם", "תלוי", "הנשיא", "כיוצא", "בו", "משיח", "וב\"ד", "פטורין"] ∧
     (words.drop 16).take 10 = ["וכל", "שהוא", "באשם", "ודאי", "נשיא", "ומשיח", "כיוצא", "בהן", "וב\"ד", "פטורין"]) ∧
    (owes true r ≠ owes false r ↔ r = .anointed) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Role) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 3 = ["הנשיא", "כיוצא", "בו"] ∧
     (words.drop 20).take 6 = ["נשיא", "ומשיח", "כיוצא", "בהן", "וב\"ד", "פטורין"]) ∧
    ((∀ c, owes c r = owes c .individual) ↔ r = .individual ∨ r = .leader) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShimonOnTwoGuiltOfferings
