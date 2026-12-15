import VerifiedTalmud.Catalog
/-! 44a:1. Only with her father’s consent. The flags say she is a minor, her father consents, she consents. Either her own consent or her father’s suffices. -/
namespace Talmud.LeviratePledgeToAMinorWidow
open Catalog

def words : List String := ["קטנה", "מן", "האירוסין", "אין", "עושים", "בה", "מאמר", "אלא", "מדעת", "אביה", "והנערה", "בין", "מדעת", "עצמה", "בין", "מדעת", "אביה", "(מה", "שאין", "כן", "בקידושין)"]

abbrev validMaamar (minor fatherConsents selfConsents : Bool) : Bool := if minor then fatherConsents else (fatherConsents || selfConsents)

theorem textualCase (s : Bool) :
    ((words.drop 0).take 10 = ["קטנה", "מן", "האירוסין", "אין", "עושים", "בה", "מאמר", "אלא", "מדעת", "אביה"]) ∧
    (validMaamar true true s = true ∧ validMaamar true false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f s : Bool) :
    ((words.drop 10).take 7 = ["והנערה", "בין", "מדעת", "עצמה", "בין", "מדעת", "אביה"]) ∧
    (validMaamar false true s = true ∧ validMaamar false f true = true ∧ validMaamar false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.LeviratePledgeToAMinorWidow
