import VerifiedTalmud.Catalog

namespace Talmud.RiceForms
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 6:1:17.
MODELING: Model Yose bar Abun's reconciliation of the four preparation reports. Group the first two and last two blessings, then test when multiple descriptions would undermine a unique selection. -/

def firstPair (ball : Prop) (separate : Prop) := ball ∨ separate

def lastPair (boiled : Prop) (torn : Prop) := boiled ∨ torn

def uniqueForm (p : Person) (ball : Prop) (separate : Prop) (boiled : Prop) (torn : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (ball ∨ separate ∨ boiled ∨ torn) ∧ ¬(ball ∧ separate) ∧ ¬(boiled ∧ torn) ∧ ¬((ball ∨ separate) ∧ (boiled ∨ torn))

theorem oneFamilyOnly (ball : Prop) (separate : Prop) (boiled : Prop) (torn : Prop) : uniqueForm «rebbi-yose-b-rebbu-abun» ball separate boiled torn → (firstPair ball separate ↔ ¬lastPair boiled torn) := by
  unfold firstPair lastPair uniqueForm at *
  grind

theorem separatingTwoDescriptions (ball : Prop) (separate : Prop) (boiled : Prop) (torn : Prop) : separate → (uniqueForm «rebbi-yose-b-rebbu-abun» ball separate boiled torn ↔ ¬ball ∧ ¬boiled ∧ ¬torn) := by
  unfold uniqueForm at *
  grind

end Talmud.RiceForms
