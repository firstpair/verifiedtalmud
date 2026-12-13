import VerifiedTalmud.Catalog
/-! Jerusalem Bava Batra 3:10:1–2. Compare opposing openings
in the Mishnah and the consent distinction attributed to Rabbi Ila.
The model restricts permission in the alley case to consent and keeps
the public street separate from both types of shared space. -/
namespace Talmud.OppositeOpenings
open Catalog

inductive Site where | shared | street | alley deriving DecidableEq
open Site
def mayOpen (p : Person) (site : Site) (consent : Prop) :=
  p = «rabbi-ila-jerusalem» ∧ (site = street ∨ (site = alley ∧ consent))
theorem change (site : Site) :
    mayOpen «rabbi-ila-jerusalem» site True ∧ ¬mayOpen «rabbi-ila-jerusalem» site False ↔ site = alley := by
  cases site <;> simp [mayOpen]
theorem distinguish (c : Prop) :
    (mayOpen «rabbi-ila-jerusalem» alley c ↔ mayOpen «rabbi-ila-jerusalem» street c) ↔ c := by simp [mayOpen]
theorem contrary (c : Prop) :
    (mayOpen «rabbi-ila-jerusalem» alley c ↔ mayOpen «rabbi-ila-jerusalem» shared c) ↔ ¬c := by simp [mayOpen]
theorem noFlatRule : ¬∃ f : Site → Prop, ∀ s c, (f s ↔ mayOpen «rabbi-ila-jerusalem» s c) := by
  rintro ⟨f,h⟩
  have a := (change alley).mpr rfl
  exact a.2 ((h _ False).mp ((h _ True).mpr a.1))

end Talmud.OppositeOpenings
