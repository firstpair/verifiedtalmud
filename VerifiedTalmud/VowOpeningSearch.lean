import VerifiedTalmud.Catalog
/-! 22b:8–10. ARGUMENT The exact number of questions is not given. Model an arbitrary list of affirmative replies followed by the one circumstance Rav Sehora says he would have declined. -/
namespace Talmud.VowOpeningSearch
open Catalog

def opens (petitioner questioner : Person) (answers : List Bool) :=
  petitioner = «rav-sechorah» ∧ questioner = «rav-nachman-b-yaakov» ∧ false ∈ answers

theorem fruitless (n : Nat) : ¬opens «rav-sechorah» «rav-nachman-b-yaakov» (List.replicate n true) := by
  simp [opens]

theorem newGround (n : Nat) (answer : Bool) :
    opens «rav-sechorah» «rav-nachman-b-yaakov» (List.replicate n true ++ [answer]) ↔ answer = false := by
  simp [opens,eq_comm]

def honorable (p : Person) (own others : Prop) := p = «rabi» ∧ own ∧ others

theorem failure (own others : Prop) (h : ¬others) :
    ¬honorable «rabi» own others := fun k => h k.2.2

end Talmud.VowOpeningSearch
