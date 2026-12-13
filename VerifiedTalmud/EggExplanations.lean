import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 3b:3. Ravina son of Rav Ulla invokes the hen's designation. The earlier answer in 3b:1–2 reads Judah as arguing on others' terms.
MODEL: Isolate the muktze obstacle and the earlier suggestion of food already available. No inference to an actual ruling.
-/
namespace Talmud.EggExplanations
open Catalog

def firstDayBar (report : Person) (laying : Prop) :=
  report = «ravina-b-rav-ullah» ∧ laying

def carriesOver (firstBar sameSanctity : Prop) :=
  firstBar ∧ sameSanctity

theorem identifies (laying same : Prop) :
    (firstDayBar «ravina-b-rav-ullah» laying ∧
      ¬ carriesOver (firstDayBar «ravina-b-rav-ullah» laying) same) ↔
      laying ∧ ¬ same := by
  simp [firstDayBar,carriesOver]; grind

theorem ambiguity (laying same : Prop) :
    (¬ carriesOver (firstDayBar «ravina-b-rav-ullah» laying) same) ↔
      (¬ laying ∨ ¬ same) := by
  simp [firstDayBar,carriesOver]
  grind

theorem notDetermined :
    ¬ ∀ l₁ l₂ s₁ s₂ : Prop,
      (carriesOver (firstDayBar «ravina-b-rav-ullah» l₁) s₁ ↔
       carriesOver (firstDayBar «ravina-b-rav-ullah» l₂) s₂) →
      (firstDayBar «ravina-b-rav-ullah» l₁ ↔ firstDayBar «ravina-b-rav-ullah» l₂) := by
  intro h
  have k := h True False False True
  simp [firstDayBar,carriesOver] at k

end Talmud.EggExplanations
