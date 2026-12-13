import VerifiedTalmud.Catalog

namespace Talmud.TavutReport
open Catalog
set_option autoImplicit false

/- Two independent stringencies. A report supports the combination if both are present. -/
def defense (speaker source : Person) (reports : Bool → Bool → Prop) :=
  speaker = «rav-tavut» ∧ source = «rav» ∧ reports true true

theorem separate_reports_insufficient :
    ∃ r, r true false ∧ r false true ∧ ¬defense «rav-tavut» «rav» r := by
  exact ⟨fun x y => x ≠ y,by decide,by decide,fun h => h.2.2 rfl⟩

theorem revision (r : Bool → Bool → Prop) (h : ¬r true true) :
    ¬defense «rav-tavut» «rav» r ∧
    defense «rav-tavut» «rav» (fun x y => r x y ∨ (x = true ∧ y = true)) :=
  ⟨fun d => h d.2.2, rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩

theorem invalid_link (r : Bool → Bool → Prop) (h : defense «rav-tavut» «rav» r) :
    ¬∀ x y, r x y → y = true → x = false := by
  intro f
  exact Bool.noConfusion (f true true h.2.2 rfl)

end Talmud.TavutReport
