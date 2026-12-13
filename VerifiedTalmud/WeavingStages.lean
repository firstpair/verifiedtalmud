import VerifiedTalmud.Catalog
/-! 19b:9. REPORT Rav Yosef reports how Rabbi Yose construes Rabbi Eliezer. The two stages have different minimum counts. -/
namespace Talmud.WeavingStages
open Catalog

def liable (reporter reader authority : Person) (begun : Bool) (count : Nat) :=
  reporter = «rav-yosef-b-chiyya» ∧ reader = «rabbi-yose-b-chalafta» ∧ authority = «rabbi-eliezer-b-hyrcanus» ∧ (if begun then 2 else 3) ≤ count

theorem gap (n : Nat) :
    (liable «rav-yosef-b-chiyya» «rabbi-yose-b-chalafta» «rabbi-eliezer-b-hyrcanus» true n ∧ ¬ liable «rav-yosef-b-chiyya» «rabbi-yose-b-chalafta» «rabbi-eliezer-b-hyrcanus» false n) ↔ n = 2 := by
  simp [liable]
  omega

theorem transfer (n : Nat) :
    liable «rav-yosef-b-chiyya» «rabbi-yose-b-chalafta» «rabbi-eliezer-b-hyrcanus» true n ↔ liable «rav-yosef-b-chiyya» «rabbi-yose-b-chalafta» «rabbi-eliezer-b-hyrcanus» false (n+1) := by
  simp [liable]

end Talmud.WeavingStages
