import VerifiedTalmud.Catalog
import VerifiedTalmud.InheritedAssets
/-! 8:7:1–2. SOURCE contrast the accounts of the land qualification. The added land condition belongs to one report, not to the shared wording. -/
namespace Talmud.OrchardInheritance
open Catalog

def closing : List String := ["לֹא", "תִמְכּוֹר", "מִפְּנֵי", "שֶׁהֵן", "שְׁבָח", "בֵּית", "אָבִיהָ."]

open InheritedAssets

def retain (view : Option Person) (qualified land : Prop) :=
  (∃ t, view = some t ∧ recorded t .orchard) ∨ (qualified ∧ land)

theorem disputedLimit (l : Prop) : retain none True l ∧ ¬ retain none False l ↔ l := by
  simp [retain]

theorem dissent (q l : Prop) : retain (some «rabbi-yehudah-b-ilai») q l := by
  exact Or.inl ⟨«rabbi-yehudah-b-ilai»,rfl,both.1⟩

theorem landOnly (q l : Prop) :
    (retain (some «rabbi-yehudah-b-ilai») q l ↔ retain none q l) ↔ q ∧ l := by
  simp [retain,recorded]

end Talmud.OrchardInheritance
