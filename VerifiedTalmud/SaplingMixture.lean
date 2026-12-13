import VerifiedTalmud.Catalog

namespace Talmud.SaplingMixture
open Catalog

/- SOURCE: Jerusalem Orlah 1:4:1,4,6–7.
MODELING: The full harvest case only. Read אחד ומאתים as one prohibited unit plus 200 permissible units, scaling linearly for like units. The distinct three-bunch discussion is not subsumed. -/

def threshold (bad good : Nat) := 200*bad ≤ good
def ordinary (intent : Prop) (bad good : Nat) := ¬ intent ∧ threshold bad good
def lenient (who : Person) (_intent : Prop) (bad good : Nat) :=
  who = «rabbi-yose-b-chalafta» ∧ threshold bad good

theorem disputed (i : Prop) (b g : Nat) :
    lenient «rabbi-yose-b-chalafta» i b g ∧ ¬ ordinary i b g ↔
    i ∧ 201*b ≤ g+b := by
  by_cases h : i <;> simp [lenient, ordinary, threshold,h] <;> omega

theorem entireUnit (g : Nat) :
    lenient «rabbi-yose-b-chalafta» True 1 (g+1) ∧
    ¬ lenient «rabbi-yose-b-chalafta» True 1 g ↔ g = 199 := by
  simp [lenient, threshold]
  omega

theorem proportional (k b g : Nat) (pos : 0 < k) (i : Prop) :
    lenient «rabbi-yose-b-chalafta» i (b*k) (g*k) ↔
    lenient «rabbi-yose-b-chalafta» i b g := by
  simp only [lenient, threshold, ← Nat.mul_assoc, Nat.mul_le_mul_right_iff pos]

theorem unequalLoss :
    lenient «rabbi-yose-b-chalafta» True 2 400 ∧
    ¬ lenient «rabbi-yose-b-chalafta» True 1 199 := by
  simp [lenient,threshold]

end Talmud.SaplingMixture
