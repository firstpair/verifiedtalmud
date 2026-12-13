import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 4:3:1-2. The anonymous rule distinguishes exclusive and shared ownership and explains favor as a favor to the priests.
MODEL: Model the garden and bathhouse rule alone. Keep the separate state-rental parallels outside its scope.
-/
namespace Talmud.GardenFavor
open Catalog

def eligible (shared favor : Prop) := shared ∨ ¬favor

theorem change (s f : Prop) :
    (eligible True f ∧ ¬eligible s f) ↔ ¬s ∧ f := by
  simp [eligible] at * <;> grind

theorem robust (s f : Prop) :
    (eligible s f ∧ eligible s (¬f)) ↔ s := by
  simp [eligible] at * <;> grind

end Talmud.GardenFavor
