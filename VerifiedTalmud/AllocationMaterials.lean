import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 26b:4-5. Naḥman and Naḥman bar Yitzḥak differ over bars of silver. Both distinguish blemished from fit animals.
MODEL: Count cases in the three categories of fit animal, blemished animal and silver. Exclude the subsequent bird objection.
-/
namespace Talmud.AllocationMaterials
open Catalog

def unallocated (v : Person) (blemished silver : Nat) :=
  blemished + if v=«rav-nahman-b-yitzhak» then silver else 0

theorem recover (b s : Nat) :
    unallocated «rav-nahman-b-yitzhak» b s-unallocated «rav-nachman-b-yaakov» b s=s := by
  simp [unallocated,«rav-nahman-b-yitzhak»,«rav-nachman-b-yaakov»]

theorem identify (a b s x y z : Nat) (h : a+b+s=x+y+z) (k : unallocated «rav-nahman-b-yitzhak» b s=unallocated «rav-nahman-b-yitzhak» y z) (m : unallocated «rav-nachman-b-yaakov» b s=unallocated «rav-nachman-b-yaakov» y z) :
    a=x ∧ b=y ∧ s=z := by
  simp [unallocated,«rav-nahman-b-yitzhak»,«rav-nachman-b-yaakov»] at *; omega

end Talmud.AllocationMaterials
