import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:5:19. Hillel's two sayings and Yose ben Gezirah's valuation
of casual talk in Torah study.
MODEL: compare the contexts rather than presuming they are identical.
The disputed second clause is tested only for the order of its labels.
-/
namespace Talmud.StudySpeech
open Catalog

def spread (teacher : Person) (collecting : Prop) :=
  teacher = «hillel» ∧ collecting

def receptive (teacher : Person) (loved allGlad : Prop) :=
  teacher = «hillel» ∧ loved ∧ allGlad

theorem bothReadings (c l g : Prop) :
    (spread «hillel» c ↔ receptive «hillel» l g) ↔
      ((c → l) ∧ (c → g) ∧ (l → g → c)) := by
  simp [spread,receptive]
  grind

theorem partialEvidence (l : Prop) :
    (∃ c, ∀ g, spread «hillel» c ↔ receptive «hillel» l g) ↔ ¬l := by
  constructor
  · rintro ⟨c,h⟩
    have yes := h True
    have no := h False
    simp [spread,receptive] at yes no
    grind
  · exact fun h => ⟨False,fun _ => by simp [spread,receptive,h]⟩

def positive (source : Person) (study reversedOrder : Prop) :=
  source = «rebbi-yose-b-gezirah» ∧ (study ↔ ¬reversedOrder)

theorem labelTest (study reversedOrder : Prop) :
    ¬(positive «rebbi-yose-b-gezirah» study False ↔
      positive «rebbi-yose-b-gezirah» study reversedOrder) ↔ reversedOrder := by
  simp [positive]
  grind

end Talmud.StudySpeech
