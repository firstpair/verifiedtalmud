import VerifiedTalmud.SigningSpan
import VerifiedTalmud.GittinGroup

/-!
SOURCE: Jerusalem Talmud Gittin 2:1:5. The comparison with ten signers assigns the permissive result on delay to Resh Lakish, as in 2:2:3. Compare Bavli Gittin 18a–b.
MODEL: Import both existing tests. Require completion, two initial witnesses and eligibility. Compare only the effect of later signatures, without assuming identical underlying instructions.
-/
namespace Talmud.OppositeSigners
open Catalog

open SigningSpan GittinGroup

def group (nextDay : Nat) : Group := ⟨True,True,nextDay=0⟩

theorem transfer (a b : Nat) (sum : a+b=10) (early : 2≤a) :
    (valid «rabbi-yochanan-b-napacha» a b ↔ ordinary «rabbi-shimon-b-lakish» (group b)) ∧
    (valid «rabbi-shimon-b-lakish» a b ↔ ordinary «rabbi-yochanan-b-napacha» (group b)) := by
  simp [valid,ordinary,group,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]
  omega

theorem simultaneousDifferences (a b : Nat) (sum : a+b=10) (early : 2≤a) :
    ((valid «rabbi-shimon-b-lakish» a b ∧ ¬ ordinary «rabbi-shimon-b-lakish» (group b)) ∧
     (ordinary «rabbi-yochanan-b-napacha» (group b) ∧ ¬ valid «rabbi-yochanan-b-napacha» a b)) ↔
    0<b := by
  simp [valid,ordinary,group,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]
  omega

theorem fourWitnessAnalogy :
    valid «rabbi-shimon-b-lakish» 2 8 ∧ ¬ valid «rabbi-yochanan-b-napacha» 2 8 ∧
    ordinary «rabbi-yochanan-b-napacha» (group 8) ∧ ¬ ordinary «rabbi-shimon-b-lakish» (group 8) := by
  simp [valid,ordinary,group,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]

end Talmud.OppositeSigners
