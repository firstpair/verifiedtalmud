import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 6:1:3. Rav Nahman bar Jacob rejects delivery where acceptance was misrepresented. The objections are answered by knowledge of the relevant law.
MODEL: Isolate the mistaken-reliance obstacle. Compare actual hand delivery with reliance on an unauthorized acceptance. Do not harmonize the distinct teaching at 6:1:5.
-/
namespace Talmud.DeliveryMistake
open Catalog

def passes (v : Person) (hand mistaken : Prop) :=
  v = «rav-nachman-b-yaakov» ∧ hand ∧ ¬ mistaken

def misled (claim knows : Prop) := claim ∧ ¬ knows

theorem knowledge (h c : Prop) :
    (passes «rav-nachman-b-yaakov» h (misled c True) ∧
    ¬ passes «rav-nachman-b-yaakov» h (misled c False)) ↔ h ∧ c := by
  simp [passes,misled]
  grind

theorem deliveryAlone (m : Prop) :
    (∃ h, passes «rav-nachman-b-yaakov» h m) ↔ ¬ m := by
  simp [passes]
  exact fun _ => ⟨True,trivial⟩

theorem indistinguishable :
    ∃ h c, passes «rav-nachman-b-yaakov» h (misled c True) ∧
    ¬ passes «rav-nachman-b-yaakov» h (misled c False) := by
  exact ⟨True,True,(knowledge True True).mpr ⟨trivial,trivial⟩⟩

end Talmud.DeliveryMistake
