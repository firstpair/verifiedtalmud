import VerifiedTalmud.Catalog
import VerifiedTalmud.JointDivision
import VerifiedTalmud.IntactMajority
/-! 76b:7. The heading resumes the broken bone rule. Compare Rav and Shmuel in 76b:8–9 for a partially attached limb. Let i and d measure intact and lost flesh and u indicate a break above the joint. Use the same partition. The disagreement concerns the rest of the animal when the majority fails above the joint. -/
namespace Talmud.TheBrokenLimbAndTheSharedMajorityTest
open Catalog

def words : List String := ["נשבר", "העצם", "כו':"]

abbrev ruling1634 := Talmud.JointDivision.statuses «rav»
abbrev permitted1634 := Talmud.IntactMajority.permitted «shmuel-(amora)»
def inPassage (p : Person) : Bool := [«rav»,«shmuel-(amora)»].contains p

theorem textualCase (i d : Nat) (u l a : Prop) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["נשבר", "העצם", "כו':"]) ∧
    (ruling1634 u (d < i) l a → (l ↔ permitted1634 True i d)) := by
  refine ⟨by decide, ?_⟩
  simp [ruling1634,permitted1634,Talmud.JointDivision.statuses,Talmud.IntactMajority.permitted]
  grind

theorem consequence (i d : Nat) (u l a : Prop) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["נשבר", "העצם", "כו':"]) ∧
    (ruling1634 u (d < i) l a → ((permitted1634 False i d ∧ ¬a) ↔ u ∧ i ≤ d)) := by
  refine ⟨by decide, ?_⟩
  simp [ruling1634,permitted1634,Talmud.JointDivision.statuses,Talmud.IntactMajority.permitted]
  grind

end Talmud.TheBrokenLimbAndTheSharedMajorityTest
