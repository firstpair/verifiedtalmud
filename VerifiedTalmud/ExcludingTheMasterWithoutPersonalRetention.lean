import VerifiedTalmud.Catalog
/-! 12b:11–12. Compare a strong reading requiring the finder herself with the weaker exclusion of her master. Test whether the implication holds for every recipient. Track the ultimate recipient. The final word refers to her master in this context. -/
namespace Talmud.ExcludingTheMasterWithoutPersonalRetention
open Catalog

def paragraph11 : List String := ["נימא", "מהאי", "נמי", "תיהוי", "תיובתא"]
def paragraph12 : List String := ["לא", "לעולם", "דאיתיה", "לאב", "ומאי", "הרי", "הן", "שלהן", "לאפוקי", "דרבה:"]

def words : List String := paragraph11 ++ paragraph12
inductive Recipient where | finder | father | master deriving DecidableEq
abbrev excludesMaster (r : Recipient) := r ≠ .master

theorem textualCase  :
    ((words.drop 0).take 5 = ["נימא", "מהאי", "נמי", "תיהוי", "תיובתא"]) ∧
    (¬ (∀ r, excludesMaster r → r = .finder)) := by
  refine ⟨by decide, ?_⟩
  intro h; exact (by decide : Recipient.father ≠ .finder) (h .father (by decide))

theorem consequence  :
    ((words.drop 7).take 2 = ["דאיתיה", "לאב"] ∧
     (words.drop 10).take 5 = ["הרי", "הן", "שלהן", "לאפוקי", "דרבה:"]) ∧
    (excludesMaster .father ∧ Recipient.father ≠ .finder) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExcludingTheMasterWithoutPersonalRetention
