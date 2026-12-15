import VerifiedTalmud.Catalog
/-! 82b:18–19. Count each participle as one listed service. The list concerns the outside exemption only. Check every constructor against the list to which the plural pronoun refers. The further liability clause continues beyond this excerpt. -/
namespace Talmud.TheTenServicesInTheOutsideExemption
open Catalog

def paragraph18 : List String := ["איתיביה", "היוצק", "והבולל", "והפותת", "המולח", "המניף", "המגיש", "והמסדר", "את", "השולחן", "המטיב", "את", "הנרות", "והקומץ", "והמקבל", "דמים", "בחוץ", "פטור"]
def paragraph19 : List String := ["ואין", "חייבין", "עליהן"]

def words : List String := paragraph18 ++ paragraph19
inductive Rite where | pour | mix | crumble | salt | wave | present | arrange | lamps | handful | receive deriving DecidableEq
open Rite
abbrev enumerated : List Rite := [pour,mix,crumble,salt,wave,present,arrange,lamps,handful,receive]
abbrev outsideExempt (r : Rite) := r ∈ enumerated

theorem textualCase  :
    ((words.drop 1).take 6 = ["היוצק", "והבולל", "והפותת", "המולח", "המניף", "המגיש"] ∧
     (words.drop 7).take 11 = ["והמסדר", "את", "השולחן", "המטיב", "את", "הנרות", "והקומץ", "והמקבל", "דמים", "בחוץ", "פטור"]) ∧
    (enumerated.length = 10 ∧ enumerated.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Rite) :
    ((words.drop 18).take 3 = ["ואין", "חייבין", "עליהן"]) ∧
    (outsideExempt r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheTenServicesInTheOutsideExemption
