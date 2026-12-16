import VerifiedTalmud.Catalog
/-! 17a:9. Keep the person valued fixed. Changing resources changes the affordability component but preserves both tariff inputs. True denotes one fixed sex category. Compute age in completed years at the vow. Later birthdays do not replace that age in the tariff inputs. -/
namespace Talmud.WhoseMeansAndWhoseAgeAtValuation
open Catalog

def words : List String := ["מתני׳", "השג", "יד", "בנודר", "והשנים", "בנידר", "והערכין", "בנערך", "והערך", "בזמן", "הערך"]

abbrev inputs139 (vowerMeans subjectAge : Nat) (subjectSex : Bool) := (vowerMeans, subjectAge, subjectSex)

theorem textualCase (m n a : Nat) :
    ((words.drop 1).take 5 = ["השג", "יד", "בנודר", "והשנים", "בנידר"] ∧
     (words.drop 6).take 2 = ["והערכין", "בנערך"]) ∧
    (m ≠ n → (inputs139 m a true).1 ≠ (inputs139 n a true).1 ∧ (inputs139 m a true).2 = (inputs139 n a true).2) := by
  refine ⟨by decide, ?_⟩
  simp

theorem consequence (birth vow delay m : Nat) :
    ((words.drop 8).take 3 = ["והערך", "בזמן", "הערך"]) ∧
    (birth ≤ vow → 0 < delay → (inputs139 m (vow - birth) false).2.1 < vow + delay - birth) := by
  refine ⟨by decide, ?_⟩
  simp; omega

end Talmud.WhoseMeansAndWhoseAgeAtValuation
